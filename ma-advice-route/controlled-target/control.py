#!/usr/bin/env python3
"""Checks for post 20337058 (project 137).  Phases as exponents (exact); sums in floating
point (tolerance 1e-9).

Variables: k blocks, each with r control bits and L data bits.  H = XOR_i Maj_L(y_i) * prod_t c_it.
f = (-1)^(H + P) * w3^R, P over F_2 of degree <= D, R over F_3 of degree <= r, both on all
variables.
K1.  Corner product.  For every pair (c0, c1) of control settings and every y:
     (a) the F_3 part of the 2^r-corner product does not depend on y;
     (b) the target part equals XOR of Maj(y_i) over the blocks where c0 and c1 differ in every
         control column.
K2.  Box inequality: |E f|^(2^r) <= E_(c0,c1) | E_y corner(c0, c1, y) |.
K3.  The generalisation noted in DONE.md: (a) and K2 still hold when the F_3 exponent is any
     sum of terms each of which misses some control column (arbitrary dependence on y) plus
     a function of the controls alone.
K4.  The Viola-Wigderson box bound for GIP (post 20337048): |E (-1)^(GIP + P) w3^R| <=
     (1 - 2^-D)^(k / 2^(D+1)) for P, R of degree <= D.  Random instances, D = 1 (k = 3, 4), D = 2
     (k = 2)."""
import itertools, random, cmath
W6 = [cmath.exp(2j * cmath.pi * e / 6) for e in range(6)]

def setup(k, r, L):
    n = k * (r + L)
    ctrl = [[i * (r + L) + t for t in range(r)] for i in range(k)]
    data = [[i * (r + L) + r + t for t in range(L)] for i in range(k)]
    return n, ctrl, data
def rand_poly(n, deg, mod, dens=0.5):
    return {m: random.randrange(1, mod) for d in range(deg + 1) for m in itertools.combinations(range(n), d) if random.random() < dens}
def ev(poly, x, mod): return sum(c for m, c in poly.items() if all(x[i] for i in m)) % mod

def run(k, r, L, D, trials, general=False):
    n, ctrl, data = setup(k, r, L)
    cidx = [v for b in ctrl for v in b]; didx = [v for b in data for v in b]
    cols = [[ctrl[i][t] for i in range(k)] for t in range(r)]
    worst = 0.0
    for trial in range(trials):
        P = rand_poly(n, D, 2)
        if not general:
            R = rand_poly(n, r, 3)
            Rf = lambda x: ev(R, x, 3)
        else:
            parts = []
            for t in range(r):                          # an arbitrary function of everything except control column t
                keep = [v for v in range(n) if v not in cols[t]]
                tab = {}
                parts.append((keep, tab))
            ctab = {}
            def Rf(x, parts=parts, ctab=ctab):
                tot = 0
                for keep, tab in parts:
                    key = tuple(x[v] for v in keep)
                    if key not in tab: tab[key] = random.randrange(3)
                    tot += tab[key]
                key = tuple(x[v] for v in cidx)
                if key not in ctab: ctab[key] = random.randrange(3)
                return (tot + ctab[key]) % 3
        def Hf(x): return sum((sum(x[v] for v in data[i]) * 2 > L) and all(x[v] for v in ctrl[i]) for i in range(k)) & 1
        F = {}
        for x in itertools.product((0, 1), repeat=n):
            F[x] = (3 * ((Hf(x) + ev(P, x, 2)) & 1), 2 * Rf(x))          # (binary part, ternary part) as exponents mod 6
        lhs = abs(sum(W6[(a + b) % 6] for a, b in F.values())) / len(F)
        tot = 0.0; npairs = 0
        ys = list(itertools.product((0, 1), repeat=len(didx)))
        cs = list(itertools.product((0, 1), repeat=len(cidx)))
        for c0 in cs:
            for c1 in cs:
                inner = 0; tern_ref = None
                active = [i for i in range(k) if all(c0[i * r + t] != c1[i * r + t] for t in range(r))]
                for y in ys:
                    eb = 0; et = 0
                    for eps in itertools.product((0, 1), repeat=r):
                        x = [0] * n
                        for i in range(k):
                            for t in range(r):
                                x[ctrl[i][t]] = (c1 if eps[t] else c0)[i * r + t]
                        for v, b in zip(didx, y): x[v] = b
                        a, b = F[tuple(x)]
                        sgn = 1 if sum(eps) % 2 == 0 else -1
                        eb += a; et += sgn * b
                    et %= 6
                    if tern_ref is None: tern_ref = et
                    assert et == tern_ref, "ternary corner product depends on y"
                    # binary part: target + P corner sum; check the target part separately
                    tgt = 0
                    for eps in itertools.product((0, 1), repeat=r):
                        x = [0] * n
                        for i in range(k):
                            for t in range(r): x[ctrl[i][t]] = (c1 if eps[t] else c0)[i * r + t]
                        for v, b in zip(didx, y): x[v] = b
                        tgt ^= Hf(x)
                    want = sum(sum(y[didx.index(v)] for v in data[i]) * 2 > L for i in active) & 1
                    assert tgt == want
                    inner += W6[(eb + et) % 6]
                tot += abs(inner) / len(ys); npairs += 1
        rhs = tot / npairs
        assert lhs ** (2 ** r) <= rhs + 1e-9, (lhs, rhs)
        worst = max(worst, lhs ** (2 ** r) / rhs if rhs > 0 else 0)
    return worst

random.seed(1)
for k, r, L, D, trials in ((2, 1, 1, 1, 30), (2, 1, 3, 1, 6), (2, 2, 1, 1, 12), (3, 1, 1, 2, 10)):
    w = run(k, r, L, D, trials)
    print(f"K1/K2: k = {k}, r = {r}, L = {L}, D = {D}: {trials} random (P, R): ternary corner product independent of y, target = XOR of "
          f"majorities on the active blocks, box inequality holds (largest ratio {w:.3f})")
random.seed(2)
for k, r, L, D, trials in ((2, 2, 1, 1, 8), (2, 1, 3, 1, 4)):
    w = run(k, r, L, D, trials, general=True)
    print(f"K3: k = {k}, r = {r}, L = {L}: {trials} random exponents built from arbitrary functions each missing a control column: "
          f"same two facts hold (largest ratio {w:.3f})")

random.seed(3)
for k, D, trials in ((3, 1, 60), (4, 1, 20), (2, 2, 60)):
    n = k * (D + 1); best = 0.0
    pts = list(itertools.product((0, 1), repeat=n))
    for trial in range(trials):
        P = rand_poly(n, D, 2); R = rand_poly(n, D, 3)
        tot = sum(W6[(3 * ((sum(all(x[b * (D + 1) + t] for t in range(D + 1)) for b in range(k)) + ev(P, x, 2)) & 1) + 2 * ev(R, x, 3)) % 6] for x in pts)
        best = max(best, abs(tot) / len(pts))
    bound = (1 - 2 ** -D) ** (k / 2 ** (D + 1))
    assert best <= bound + 1e-9
    print(f"K4: GIP, k = {k}, D = {D}: largest correlation over {trials} random (P, R) of degree <= D: {best:.4f} <= bound {bound:.4f}")
