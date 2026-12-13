#!/usr/bin/env python3
"""Project 256 (a): end-to-end trace of the corrected control template of 20345505 at D = 2, n = 2, q = 16 (self-contained).

Toy instantiation (mine; the post fixes D, n, q but not the tape length at this size):
  * 256 sites (x, y) in GF(16)^2, each holding one GF(16) symbol (4 configuration bits; 1024 bits in all).
  * Outer map: c_ab = sum_{x,y} x^a y^b s_xy for a, b in {0, 1}  (2 x 16 Vandermonde along each axis): 4 output symbols.
  * I use all 4 bits of every output symbol (16 programmed bits) instead of one fixed functional per symbol:
    bit 0 = flag, then n^2 = 4 tapes of R = 3 bits each (12 bits), 3 bits unused.
  * Circuit: C_s(x) = flag AND [x is not one of the 4 listed tapes], for x in {0,1}^3.
  * A site counts as free only if none of its 4 bits was read (the per-site decoder of the post is not modelled).
Blank template: all symbols 0, so flag = 0 and C = 0 everywhere.
Game: an adaptive prober reads configuration bits and queries the circuit on at most n^2 = 4 tapes; every answer
is the blank one (0).  Afterwards the free sites are programmed so that flag = 1 and the listed tapes are exactly
the queried ones (padded by repeats).  The script then REPLAYS the prober against the programmed circuit and checks
that every answer is unchanged, and that the programmed circuit is 1 on every tape that was not queried.
Probers: random adaptive (the next action depends on a hash of the transcript), and adversarial ones that read
everything except a chosen set T of free sites, T containing a largest zero set of a combination plus extra sites."""
import itertools, random, hashlib
random.seed(256)
MOD = 0b10011
def gmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a & 16: a ^= MOD
    return r
INV = {a: next(b for b in range(1, 16) if gmul(a, b) == 1) for a in range(1, 16)}
SITES = [(x, y) for x in range(16) for y in range(16)]
ROWS = [(a, b) for a in (0, 1) for b in (0, 1)]
def coef(a, b, x, y): return gmul(x if a else 1, y if b else 1)          # x^a y^b
def outer(s):                                                            # s: dict site -> symbol
    out = []
    for (a, b) in ROWS:
        acc = 0
        for (x, y), v in s.items():
            if v: acc ^= gmul(coef(a, b, x, y), v)
        out.append(acc)
    return out
def decode(c):
    bits = [(c[i // 4] >> (i % 4)) & 1 for i in range(16)]; flag = bits[0]; tapes = [bits[1 + 3 * t] | (bits[2 + 3 * t] << 1) | (bits[3 + 3 * t] << 2) for t in range(4)]
    return flag, tapes
def encode(flag, tapes):
    bits = [flag] + [(t >> k) & 1 for t in tapes for k in range(3)] + [0, 0, 0]; return [sum(bits[4 * i + k] << k for k in range(4)) for i in range(4)]
def circuit(s, x):
    flag, tapes = decode(outer(s)); return int(flag and x not in tapes)
def solve(free, target):
    """Find symbols on the free sites (others 0) with outer = target.  Gaussian elimination over GF(16)."""
    free = list(free); M = [[coef(a, b, x, y) for (x, y) in free] + [target[r]] for r, (a, b) in enumerate(ROWS)]; piv = []
    r = 0
    for c in range(len(free)):
        p = next((i for i in range(r, 4) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; inv = INV[M[r][c]]; M[r] = [gmul(inv, v) for v in M[r]]
        for i in range(4):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [v ^ gmul(f, w) for v, w in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == 4: break
    if r < 4: return None
    s = {site: 0 for site in SITES}
    for i, c in enumerate(piv): s[free[c]] = M[i][-1]
    return s
class Prober:
    """Deterministic adaptive strategy: action = f(transcript).  kinds: 'random' or 'avoid' (reads all bits outside a set T)."""
    def __init__(self, seed, kind, T=None, nbits=600, ntapes=4): self.seed, self.kind, self.T, self.nbits, self.ntapes = seed, kind, T, nbits, ntapes
    def run(self, answer_bit, answer_tape):
        tr = []; h = lambda: int(hashlib.sha256((str(self.seed) + repr(tr)).encode()).hexdigest(), 16)
        if self.kind == "random":
            for step in range(self.nbits):
                v = h(); site = SITES[v % 256]; bit = (v >> 20) % 4; tr.append(("bit", site, bit, answer_bit(site, bit)))
                if step % (self.nbits // self.ntapes) == 0 and sum(1 for t in tr if t[0] == "tape") < self.ntapes:
                    x = (h() >> 7) % 8; tr.append(("tape", x, answer_tape(x)))
        else:
            order = [s_ for s_ in SITES if s_ not in self.T]
            for i, site in enumerate(order):
                for bit in range(4): tr.append(("bit", site, bit, answer_bit(site, bit)))
                if i % 60 == 0 and sum(1 for t in tr if t[0] == "tape") < self.ntapes:
                    x = (h() >> 7) % 8; tr.append(("tape", x, answer_tape(x)))
        return tr
def play(prober):
    blank = {site: 0 for site in SITES}
    tr0 = prober.run(lambda site, bit: 0, lambda x: 0)                                   # every answer is the blank one
    read = {t[1] for t in tr0 if t[0] == "bit"}; free = [s_ for s_ in SITES if s_ not in read]; queried = [t[1] for t in tr0 if t[0] == "tape"]
    tapes = (queried + [queried[0]] * 4)[:4] if queried else [0, 0, 0, 0]
    s = solve(free, encode(1, tapes))
    if s is None: return dict(ok=False, free=len(free), reason="restricted map not onto")
    tr1 = prober.run(lambda site, bit: (s[site] >> bit) & 1, lambda x: circuit(s, x))    # replay against the programmed circuit
    flag, listed = decode(outer(s)); exceptional = [x for x in range(8) if circuit(s, x) == 0]
    return dict(ok=(tr0 == tr1 and flag == 1 and set(exceptional) == set(queried) and len(set(listed)) <= 4 and all(circuit(s, x) == 1 for x in range(8) if x not in queried)),
                free=len(free), probes=len(tr0), queried=queried, exceptional=exceptional, blank_all_zero=all(circuit(blank, x) == 0 for x in range(8)), programmed_sites=sum(1 for v in s.values() if v))
# largest zero set of a nonzero combination (exhaustive over all 65535, as in project 182)
best = (0, None)
for lam in itertools.product(range(16), repeat=4):
    if not any(lam): continue
    z = [site for site in SITES if (lam[0] ^ gmul(lam[1], site[1]) ^ gmul(lam[2], site[0]) ^ gmul(lam[3], gmul(site[0], site[1]))) == 0]
    if len(z) > best[0]: best = (len(z), z)
print(f"largest zero set of a nonzero combination of the 4 output rows: {best[0]} of 256 sites (so any 32 free sites suffice here; the post's bound is > 64)")
res = [play(Prober(seed, "random", nbits=random.choice((300, 600, 900)))) for seed in range(40)]
print(f"random adaptive probers: {sum(r['ok'] for r in res)} of {len(res)} runs replay exactly; free sites between {min(r['free'] for r in res)} and {max(r['free'] for r in res)}; probes per run up to {max(r['probes'] for r in res)}")
adv = []
for trial in range(40):
    extra = random.sample([s_ for s_ in SITES if s_ not in best[1]], 65 - best[0]); adv.append(play(Prober(1000 + trial, "avoid", T=set(best[1]) | set(extra))))
print(f"adversarial probers (read all 4 bits of every site outside a 65-site set containing the largest zero set): {sum(r['ok'] for r in adv)} of {len(adv)} replay exactly; free sites {adv[0]['free']}")
tight = [play(Prober(2000 + trial, "avoid", T=set(best[1]) | {random.choice([s_ for s_ in SITES if s_ not in best[1]])})) for trial in range(40)]
print(f"at the toy threshold (32 free sites = largest zero set plus one): {sum(r['ok'] for r in tight)} of {len(tight)} replay exactly")
fail = play(Prober(3000, "avoid", T=set(best[1])))
print(f"control (free set = the zero set itself, 31 sites): programming fails as it must: {not fail['ok']} ({fail.get('reason')})")
ex = res[0]; print(f"one run in full: {ex['probes']} probes, {ex['free']} free sites, queried tapes {ex['queried']}, programmed circuit is 0 exactly on {ex['exceptional']} and 1 on the other {8 - len(ex['exceptional'])} tapes, {ex['programmed_sites']} sites changed, blank circuit all zero: {ex['blank_all_zero']}")
assert all(r['ok'] for r in res + adv + tight) and not fail['ok']
