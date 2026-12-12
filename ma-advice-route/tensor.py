#!/usr/bin/env python3
"""Project 182, addendum (post 20345505): exact small checks of the tensor-Vandermonde template.

E1  D = 2, n = 2, q = 16 (= 4Dn): every nonzero combination of the n^D output rows is a polynomial
    with at most q^D/4 zeros on the grid (all 65,535 combinations enumerated), so any set of more
    than q^D/4 free sites programs all outputs; confirmed by rank on random and adversarial sets.
E2  Larger cases by the worst product-form polynomials and random ones: D = 2, n = 3, q = 32 and
    D = 3, n = 2, q = 32.
E3  A nonzero field element is detected by exactly q/2 of the q - 1 nonzero binary functionals;
    hence weight >= (3/4)(q/2)/(q-1) > 3/8 of the blocks.
E4  The site-counting inequality: unread fraction > 4/p forces a fraction > 2/p of good sites."""
import itertools, random, sys
sys.path.insert(0, ".")
from lemma_core import GF
from fractions import Fraction as Fr
random.seed(1820)
def table(r):
    F = GF(r); q = 1 << r
    return [[F.mul(a, b) for b in range(q)] for a in range(q)], F

print("E1")
T, F = table(4); q = 16; mx = 0
pts = [(x, y) for x in range(q) for y in range(q)]
for lam in itertools.product(range(q), repeat=4):
    if not any(lam): continue
    a, b, c, d = lam                                             # a + b x + c y + d xy
    z = 0
    for x in range(q):
        u = a ^ T[b][x]; v = c ^ T[d][x]                        # u + v y
        if v == 0: z += q if u == 0 else 0
        else: z += 1
    mx = max(mx, z)
assert mx <= q * q // 4
print(f"  all 65535 nonzero combinations: at most {mx} zeros on the 256-point grid (bound q^D/4 = 64; Schwartz-Zippel gives D(n-1)q^(D-1) = 32)")
def rank_gf(rows, F, q):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        p = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]; iv = F.inv(rows[rk][c]); rows[rk] = [F.mul(iv, x) for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]; rows[i] = [x ^ F.mul(f, y) for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
cnt = 0
for trial in range(40):
    if trial % 2 == 0: S = random.sample(pts, 65)
    else:                                                        # adversarial: the zero set of (x - a)(y - b) plus random points up to 65
        a0, b0 = random.randrange(q), random.randrange(q); S = [p for p in pts if p[0] == a0 or p[1] == b0]; rest = [p for p in pts if p not in S]; S += random.sample(rest, 65 - len(S))
    rows = [[1, x, y, T[x][y]] for (x, y) in S]                  # site -> its column of the 4 x q^2 matrix
    assert rank_gf(rows, F, q) == 4; cnt += 1
print(f"  {cnt} sets of 65 free sites (random, and containing the largest zero set): the restricted map onto the 4 output symbols has full rank")

print("E2")
T5, F5 = table(5); q = 32
def pw(x, e):
    out = 1
    for _ in range(e): out = T5[out][x]
    return out
for (D, n) in ((2, 3), (3, 2)):
    assert q >= 4 * D * n; worst = 0
    for trial in range(60):
        if trial < 20:                                           # product form: prod_k prod_{j < n-1} (x_k - a_kj)
            roots = [random.sample(range(q), n - 1) for _ in range(D)]
            nz = 1
            for k in range(D): nz *= q - (n - 1)
            zeros = q ** D - nz
        else:
            coef = {e: random.randrange(q) for e in itertools.product(range(n), repeat=D)}; zeros = 0
            for pt in itertools.product(range(q), repeat=D):
                acc = 0
                for e, c in coef.items():
                    if c:
                        t = c
                        for k in range(D): t = T5[t][pw(pt[k], e[k])]
                        acc ^= t
                zeros += (acc == 0)
        worst = max(worst, zeros)
    assert 4 * worst <= q ** D
    print(f"  D = {D}, n = {n}, q = 32: largest zero count seen {worst} of {q ** D} (bound q^D/4 = {q ** D // 4}; product form gives q^D - (q-n+1)^D = {q ** D - (q - n + 1) ** D})")

print("E3")
for r in (3, 4, 5):
    Tq, Fq = table(r); q = 1 << r
    # binary linear functionals on GF(2^r) as bitmask dot products
    for v in range(1, q):
        assert sum(1 for phi in range(1, q) if bin(phi & v).count("1") & 1) == q // 2
    print(f"  q = {q}: every nonzero element has exactly {q // 2} of the {q - 1} nonzero functionals equal to 1; weight fraction >= (3/4)*{q // 2}/{q - 1} = {0.75 * (q // 2) / (q - 1):.4f} > 3/8")

print("E4")
for p in range(5, 200):
    # worst case: good sites fully unread, others exactly 2/p unread; unread > 4/p forces good fraction phi with phi + (1-phi) 2/p > 4/p
    phi = Fr(2, p) / (1 - Fr(2, p)); assert phi > Fr(2, p)
print("  p = 5..199: unread fraction > 4/p with non-good sites at most 2/p unread forces a good fraction > (2/p)/(1 - 2/p) > 2/p")
