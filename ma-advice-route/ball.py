#!/usr/bin/env python3
"""Project 188 (post 20346437): exact small checks of each lemma, and the arithmetic of the iteration.

V1  Nesting: for arbitrary W and I inside J, the greedy bases (degree, then mask order) satisfy
    D_I inside D_J, masks of D_I lie inside I, |D_I| = |T_I|.
V2  Isotropy: for W = support of f with deg f <= R - h, and c = h - 1 - 2j linear forms that vanish on I,
    the degree <= j evaluations on the survivors are self-orthogonal, so their rank is <= (survivors)/2;
    hence D_I has at least |T_I| - (survivors)/2 masks of size > j.  Random polynomials and XORs of flats.
V3  Doubling: C(2m - s, m - s)/C(2m, m) <= 2^-s; and for every threshold tau,
    #{masks of D_J larger than tau} >= 2^(tau+1) * min over m-subsets I of J of #{masks of D_I larger than tau}.
V4  The iteration: least n for which the excess passes k with the post's m = n^(9/4), and with a
    better starting size; the range of degree surplus the method covers."""
import itertools, random
from math import comb, log2, lgamma, log, ceil, floor
random.seed(188)
par = lambda x: bin(x).count("1") & 1
def reduce_into(basis, x):
    for b in basis: x = min(x, x ^ b)
    return x
def order(v): return sorted(range(1 << v), key=lambda m: (bin(m).count("1"), m))
def greedy(points, v, ORD):
    basis = []; D = []
    for m in ORD:
        x = sum(1 << i for i, y in enumerate(points) if y & m == m); x = reduce_into(basis, x)
        if x: basis.append(x); basis.sort(reverse=True); D.append(m)
        if len(D) == len(points): break
    return D
def rank_deg(points, v, j):
    basis = []
    for m in range(1 << v):
        if bin(m).count("1") <= j:
            x = reduce_into(basis, sum(1 << i for i, y in enumerate(points) if y & m == m))
            if x: basis.append(x); basis.sort(reverse=True)
    return len(basis)
def anf(table, v):
    a = list(table)
    for i in range(v):
        for x in range(1 << v):
            if (x >> i) & 1: a[x] ^= a[x ^ (1 << i)]
    return a

print("V1")
cnt = 0
for trial in range(150):
    v = random.randint(5, 8); ORD = order(v); W = random.sample(range(1 << v), random.randint(4, 1 << (v - 1)))
    J = random.getrandbits(v) | random.getrandbits(v); I = J & random.getrandbits(v)
    TI = [x for x in W if x & ~I == 0]; TJ = [x for x in W if x & ~J == 0]
    DI = greedy(TI, v, ORD) if TI else []; DJ = greedy(TJ, v, ORD) if TJ else []
    assert len(DI) == len(TI) and len(DJ) == len(TJ) and set(DI) <= set(DJ) and all(m & ~I == 0 for m in DI); cnt += 1
print(f"  {cnt} random supports on 5 to 8 bits with I inside J: |D_I| = |T_I|, masks of D_I inside I, D_I inside D_J")

print("V2")
def check_isotropy(R, h, ftab, label):
    W = [x for x in range(1 << R) if ftab[x]]; ORD = order(R); n_ok = 0
    for rep in range(6):
        I = random.getrandbits(R) & random.getrandbits(R) | 1; TI = [x for x in W if x & ~I == 0]
        if len(TI) < 2: continue
        for j in range(0, (h - 1) // 2 + 1):
            c = h - 1 - 2 * j
            forms = [random.getrandbits(R) & ~I for _ in range(c)]
            S = [x for x in W if all(par(l & x) == 0 for l in forms)]; assert set(TI) <= set(S)
            monos = [m for m in range(1 << R) if bin(m).count("1") <= j]
            vecs = [sum(1 << i for i, y in enumerate(S) if y & m == m) for m in monos]
            for a in vecs[:40]:
                for b in vecs[:40]: assert par(a & b) == 0                 # self-orthogonal (including a = b)
            rk = rank_deg(S, R, j); assert 2 * rk <= len(S)
            DI = greedy(TI, R, ORD); small = sum(1 for m in DI if bin(m).count("1") <= j)
            assert small == rank_deg(TI, R, j) <= rk and len(TI) - small >= len(TI) - len(S) / 2; n_ok += 1
    return n_ok
tot = 0
for trial in range(10):
    R, h = 9, 5
    co = [1 if (bin(m).count("1") <= R - h and random.random() < random.choice((0.05, 0.3))) else 0 for m in range(1 << R)]
    tot += check_isotropy(R, h, anf(co, R), "random polynomial")
for trial in range(10):
    R, h = 10, 5; tab = [0] * (1 << R)
    for _ in range(random.randint(2, 7)):                        # XOR of indicators of affine flats of dimension h (degree R - h each)
        forms = []
        while len(forms) < R - h:
            l = random.getrandbits(R)
            if l and len({*forms, l}) > len(forms): forms.append(l)
        rhs = [random.randrange(2) for _ in forms]
        for x in range(1 << R):
            if all(par(l & x) == b for l, b in zip(forms, rhs)): tab[x] ^= 1
    a = anf(tab, R); assert max((bin(m).count("1") for m in range(1 << R) if a[m]), default=0) <= R - h
    tot += check_isotropy(R, h, tab, "flats")
print(f"  10 random polynomials (9 bits, degree <= 4) and 10 XORs of 5-flats (10 bits): {tot} (I, j) cases; survivors' evaluations of degree <= j are self-orthogonal, rank <= survivors/2, "
      f"and D_I has at least |T_I| - survivors/2 masks of size > j")

print("V3")
for m in range(1, 200):
    for s in range(0, m + 1): assert comb(2 * m - s, m - s) * 2 ** s <= comb(2 * m, m)
cnt = 0
for trial in range(40):
    v = 8; ORD = order(v); W = random.sample(range(1 << v), random.randint(30, 160)); m = 3
    Jbits = random.sample(range(v), 2 * m); J = sum(1 << i for i in Jbits)
    DJ = greedy([x for x in W if x & ~J == 0], v, ORD)
    DIs = []
    for sub in itertools.combinations(Jbits, m):
        I = sum(1 << i for i in sub); TI = [x for x in W if x & ~I == 0]; DIs.append(greedy(TI, v, ORD) if TI else [])
    for tau in range(0, m):
        big_J = sum(1 for mk in DJ if bin(mk).count("1") > tau); mn = min(sum(1 for mk in D if bin(mk).count("1") > tau) for D in DIs)
        assert big_J >= 2 ** (tau + 1) * mn; cnt += 1
print(f"  C(2m - s, m - s) <= 2^-s C(2m, m) for m < 200; {cnt} (J, tau) cases on 8 bits with all 20 3-subsets of a 6-set: the doubling inequality holds")

print("V4")
def works(x, gamma, exact_binom):
    """n = 2^x, in the log domain: beta = b/n.  b_0 = t log2(m/t) (or t log2(e m/t) - small, for the exact binomial) with t = n/ceil(x)"""
    cx = ceil(x); beta0 = ((gamma - 1) * x + log2(cx) + (1.4427 - 1.0 / max(1.0, (gamma - 1) * x) if exact_binom else 0.0)) / cx
    six = 6 * 2.0 ** (-x) if x < 1000 else 0.0
    e0 = beta0 - 1 - six                                         # excess over n + 6, divided by n
    if e0 <= 0 or gamma >= 4: return False
    r = floor((4 - gamma) * x - 1e-9)                            # number of doublings, floor(log2(R/m))
    return log2(e0) + r * log2(1.5) > x                          # e_0 * 1.5^r > about n^2 - n - 6
def threshold(gamma_fn, exact_binom):
    x = 3.0
    while x < 3000:
        if all(works(x + d, gamma_fn(x + d), exact_binom) for d in [i * 0.25 for i in range(0, 400)]): return x
        x += 0.25
    return None
x1 = threshold(lambda x: 2.25, False); x2 = threshold(lambda x: 2.25, True)
print(f"  the post's choice m = n^(9/4): the contradiction is reached for all n from about 2^{x1} with (m/t)^t, and from about 2^{x2} with the binomial estimated as (e m/t)^t")
best = None
for g100 in range(202, 229):
    xg = threshold(lambda x, g=g100 / 100: g, True)
    if xg is not None and (best is None or xg < best[0]): best = (xg, g100 / 100)
print(f"  the best fixed exponent: m = n^{best[1]} works for all n from about 2^{best[0]}")
def best_gamma(x):
    for g1000 in range(2005, 2290, 5):
        if works(x, g1000 / 1000, True): return g1000 / 1000
    return None
xs = [x / 4 for x in range(12, 2000)]
first = next(x for i, x in enumerate(xs) if all(best_gamma(y) is not None for y in xs[i:i + 400]))
print(f"  letting the exponent depend on n (always below 4 - 1/log2(1.5) = {4 - 1 / log2(1.5):.4f}): works for all n from about 2^{first} (exponent {best_gamma(first)} there)")
print(f"  degree surplus c in place of n (degree <= R - k + c): the method needs (gamma - 1) n > c and gamma < {4 - 1 / log2(1.5):.4f}, so it covers c < {3 - 1 / log2(1.5):.4f} n; the flat construction has counterexamples from c = (2 + eps) n")
