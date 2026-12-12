#!/usr/bin/env python3
"""Project 201 A (post 20348161): exhaustive toy check of the last-layer switching game and its decoding.

M variables, each index j with K attached width-<=k DNFs.  theta plays the role of eps p M.
S1  For every restriction, decide the game with budget t exactly (minimax over the choice of the bad index).
S2  For every losing restriction and every sequence of choices of bad indices (replies fixed by the adversary):
    the transcript has a <= L and a + L > t; the probabilities prod 1/|bad| sum to 1 and each is < theta^-a.
S3  Encode (stars replaced by the hypothetical value of j and the satisfying bits of the first unfalsified term) and
    decode from the encoded restriction and the record (lengths, indices, output numbers, slots, actual bits) only,
    using "first satisfied term"; the decoder must return the original restriction and choices.  The map is injective.
S4  Per class of step lengths, the number of distinct records is at most (MK)^a k^L 2^(a+L).
S5  Exact losing mass as a function of p against sum_{L > t/2} (512 K k p / eps)^L with eps = theta / (p M)."""
import itertools, random
from fractions import Fraction
from functools import lru_cache
random.seed(201)
STAR = 2

def run_instance(M, K, k, nterms, theta, t, seed):
    rnd = random.Random(seed)
    def rand_dnf():
        d = []
        for _ in range(nterms):
            vs = rnd.sample(range(M), rnd.randint(1, k)); d.append(tuple((v, rnd.randint(0, 1)) for v in vs))
        return tuple(d)
    att = [[rand_dnf() for _ in range(K)] for _ in range(M)]
    def term_state(term, rho):                                   # 0 falsified, 1 satisfied, 2 open
        open_ = False
        for v, b in term:
            if rho[v] == STAR: open_ = True
            elif rho[v] != b: return 0
        return 2 if open_ else 1
    def restricted_values(dnf, rho, exclude):
        live = sorted({v for term in dnf for v, _ in term if rho[v] == STAR and v not in exclude})
        vals = set()
        for bits in itertools.product((0, 1), repeat=len(live)):
            r = list(rho)
            for v, b in zip(live, bits): r[v] = b
            vals.add(any(term_state(term, r) == 1 for term in dnf))
        return vals
    def depends_on_others(dnf, rho, j):
        for b in (0, 1):
            r = list(rho); r[j] = b
            if len(restricted_values(dnf, r, ())) == 2: return b
        return None
    @lru_cache(maxsize=None)
    def bad(rho):
        return tuple(j for j in range(M) if rho[j] == STAR and any(depends_on_others(d, rho, j) is not None for d in att[j]))
    @lru_cache(maxsize=None)
    def choice(rho, j):
        for o, d in enumerate(att[j]):
            b = depends_on_others(d, rho, j)
            if b is not None:
                r = list(rho); r[j] = b
                for ti, term in enumerate(d):
                    if term_state(term, r) != 0:
                        slots = tuple(s for s, (v, _) in enumerate(term) if r[v] == STAR)
                        assert len(slots) >= 1
                        return o, b, ti, slots
        raise AssertionError
    @lru_cache(maxsize=None)
    def lose(rho, B):
        bd = bad(rho)
        if len(bd) <= theta: return False
        return all(reply(rho, B, j) is not None for j in bd)
    @lru_cache(maxsize=None)
    def reply(rho, B, j):
        """Adversary's reply to the choice j in a state: ('over', zeros) if the budget is exceeded, the first
        answers keeping the state losing, or None if every answer wins."""
        o, b, ti, slots = choice(rho, j); term = att[j][o][ti]; vs = [term[s][0] for s in slots]
        if 1 + len(vs) > B: return ("over", (0,) * (1 + len(vs)))
        for ans in itertools.product((0, 1), repeat=1 + len(vs)):
            r = list(rho); r[j] = ans[0]
            for v, a_ in zip(vs, ans[1:]): r[v] = a_
            if lose(tuple(r), B - 1 - len(vs)): return ("go", ans)
        return None
    stats = dict(losing=0, transcripts=0, classes={}, codes=set(), massterms=[])
    for rho in itertools.product((0, 1, STAR), repeat=M):
        if not lose(rho, t): continue
        stats["losing"] += 1; total_w = Fraction(0)
        def walk(cur, B, enc, rec, w, a, L):
            nonlocal total_w
            bd = bad(cur); assert len(bd) > theta
            for j in bd:
                o, b, ti, slots = choice(cur, j); term = att[j][o][ti]; vs = [term[s][0] for s in slots]
                kind, ans = reply(cur, B, j)
                enc2 = list(enc); enc2[j] = b
                for s in slots: enc2[term[s][0]] = term[s][1]
                rec2 = rec + ((len(vs), j, o, slots, ans),); w2 = w / len(bd); a2 = a + 1; L2 = L + len(vs)
                if kind == "over":
                    assert a2 <= L2 and a2 + L2 > t and w2 < Fraction(1, max(theta, 1)) ** a2 + (1 if theta == 0 else 0)
                    total_w += w2; finish(rho, tuple(enc2), rec2, a2, L2)
                else:
                    r = list(cur); r[j] = ans[0]
                    for v, a_ in zip(vs, ans[1:]): r[v] = a_
                    walk(tuple(r), B - 1 - len(vs), enc2, rec2, w2, a2, L2)
        def finish(orig, enc, rec, a, L):
            # decode from (enc, rec) alone
            sigma = list(enc); touched = []
            for (l, j, o, slots, ans) in rec:
                d = att[j][o]; first = next(ti for ti, term in enumerate(d) if term_state(term, sigma) == 1)
                term = d[first]; vs = [term[s][0] for s in slots]; assert len(vs) == l
                sigma[j] = ans[0]
                for v, a_ in zip(vs, ans[1:]): sigma[v] = a_
                touched += [j] + vs
            assert len(set(touched)) == len(touched) == a + L
            for v in touched: sigma[v] = STAR
            assert tuple(sigma) == orig
            code = (enc, rec); assert code not in stats["codes"]; stats["codes"].add(code)
            lengths = tuple(r[0] for r in rec); stats["classes"].setdefault(lengths, set()).add(rec)
            stats["transcripts"] += 1
        walk(rho, t, list(rho), (), Fraction(1), 0, 0)
        assert total_w == 1
        stats["massterms"].append(sum(1 for x in rho if x == STAR))
    for lengths, recs in stats["classes"].items():
        a = len(lengths); L = sum(lengths); assert len(recs) <= (M * K) ** a * k ** L * 2 ** (a + L)
    return stats

tot_l = tot_t = 0; inst = 0; masses = []
for seed in range(24):
    M, K, k = 6, 2, 2; theta = 1; t = 3
    st = run_instance(M, K, k, 3, theta, t, seed); inst += 1; tot_l += st["losing"]; tot_t += st["transcripts"]; masses.append(st["massterms"])
print(f"S1-S4: {inst} random instances (M = 6 variables, K = 2 DNFs of width <= 2 with 3 terms per index, threshold 1, budget 3):")
print(f"  {tot_l} losing restrictions of {inst * 3 ** 6}; {tot_t} transcripts; in every one a <= L, a + L > t, probabilities sum to 1 per restriction and each is < theta^-a;")
print("  the decoder (first satisfied term, recorded slots and actual bits; the encoded bits are read from the restriction) returns the original restriction in every case; the code map is injective; record counts are within (MK)^a k^L 2^(a+L)")
for seed in range(6):
    st = run_instance(7, 1, 3, 4, 1, 4, 1000 + seed); tot_l += st["losing"]; tot_t += st["transcripts"]
print(f"  6 more instances with M = 7, K = 1, width <= 3, budget 4: same; totals now {tot_l} losing restrictions, {tot_t} transcripts")
print("S5: exact losing mass against the lemma's bound, eps = theta/(pM), M = 6, K = 2, k = 2, t = 3:")
for p in (0.002, 0.005, 0.008):
    worst = 0.0
    for ms in masses:
        worst = max(worst, sum(p ** s * ((1 - p) / 2) ** (6 - s) for s in ms))
    x = 512 * 2 * 2 * p * p * 6 / 1; bound = sum(x ** L for L in range(2, 200))
    print(f"  p = {p}: largest exact losing mass over the 24 instances = {worst:.3e}; bound sum_(L>t/2) (512Kkp/eps)^L = {bound:.3e}"); assert worst <= bound
