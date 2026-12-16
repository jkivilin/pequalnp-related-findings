"""Genus-1 check of the higher-genus construction (card 3cb2ac338c5f).

Curve E: y^2 + y = x^3 over L = F4 (9 rational points, group of order 9).
K = GF(2^20) = residue field of a degree-10 place p = (x0, y0) of E over F4.
D_min = O (degree 1 = 2g - 1).  For an affine rational point P_i = (x_i, y_i) the
function g_i = (y + y_i + 1)/(x + x_i) lies in L(O + P_i) minus L(O), so
L(O + sum_{i in S} P_i) = span_L(1, g_i : i in S) (dimension 1 + |S|).
F2-basis of K: {l * b} for l in {1, w} (w of order 3) and b in
{1, g_1(p), ..., g_8(p), z} (z completes an L-basis).  For |S| = 4 the set J_S
(F2-span of l*1, l*g_i, i in S) has F2-dimension 10 = n/2.
Prediction: V_{J_S} and V_{J_T} lie in one K*-orbit when sum_S P_i = sum_T P_i
in E(F4) (then S - T is principal).  The script computes the exact classes
(all d in K*) and compares.
"""
import sys, os, itertools, random
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import mul, inv, power, Basis, independent, is_irreducible

n = 20
poly = 0x100009  # x^20 + x^3 + 1
assert is_irreducible(poly, n)
rng = random.Random(3)
q1 = (1 << n) - 1
while True:
    w = power(rng.randrange(2, 1 << n), q1 // 3, n, poly)
    if w != 1:
        break
F4 = [0, 1, w, w ^ 1]
assert mul(w, w, n, poly) == w ^ 1


def f(x):
    return power(x, 3, n, poly)


pts = [(x, y) for x in F4 for y in F4 if mul(y, y, n, poly) ^ y == f(x)]
assert len(pts) == 8, len(pts)
O = None


def add(P, Q):
    """group law on y^2 + y = x^3 (a3 = 1, a4 = a6 = 0) over K."""
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 == y2 ^ 1:
            return None
        lam = mul(x1, x1, n, poly)  # doubling: (x1^2 + a4)/a3
    else:
        lam = mul(y1 ^ y2, inv(x1 ^ x2, n, poly), n, poly)
    x3 = mul(lam, lam, n, poly) ^ (x1 if x1 != x2 else 0) ^ (x2 if x1 != x2 else 0)
    y3 = mul(lam, x1 ^ x3, n, poly) ^ y1 ^ 1
    return (x3, y3)


# group sanity: closure on E(F4), order 9, associativity
allp = [None] + pts
for P in allp:
    for Q in allp:
        R = add(P, Q)
        assert R is None or R in pts
for P, Q, R in itertools.product(allp, repeat=3):
    assert add(add(P, Q), R) == add(P, add(Q, R))


def gsum(S):
    R = None
    for i in S:
        R = add(R, pts[i])
    return R


# solve y^2 + y = c in K (F2-linear map y -> y^2 + y)
def solve_as(c):
    cols = [mul(1 << t, 1 << t, n, poly) ^ (1 << t) for t in range(n)]
    # Gaussian elimination on augmented system sum_t a_t cols[t] = c
    rows = {}
    for t, v in enumerate(cols):
        comb = 1 << t
        for b in sorted(rows, reverse=True):
            if v >> b & 1:
                v ^= rows[b][0]
                comb ^= rows[b][1]
        if v:
            rows[v.bit_length() - 1] = (v, comb)
    comb = 0
    for b in sorted(rows, reverse=True):
        if c >> b & 1:
            c ^= rows[b][0]
            comb ^= rows[b][1]
    return comb if c == 0 else None


while True:
    x0 = rng.randrange(2, 1 << n)
    if any(power(x0, 4 ** dd, n, poly) == x0 for dd in (1, 2, 5)):
        continue  # x0 must generate GF(4^10) over F4
    y0 = solve_as(f(x0))
    if y0 is not None:
        break
assert mul(y0, y0, n, poly) ^ y0 == f(x0)
bL = [1] + [mul(y0 ^ yi ^ 1, inv(x0 ^ xi, n, poly), n, poly) for (xi, yi) in pts]
while True:
    z = rng.randrange(1, 1 << n)
    B = []
    for b in bL + [z]:
        B += [b, mul(w, b, n, poly)]
    if independent(B):
        break
print("curve y^2+y=x^3 over F4: 8 affine points, group order 9; place of degree 10, K = GF(2^20); basis independent")


def Jmask(S):
    idx = [0, 1] + [j for i in S for j in (2 * (i + 1), 2 * (i + 1) + 1)]
    return sum(1 << j for j in idx)


# exact class structure: for each 4-subset S compute all patterns of U = V_{J_S}
bas = Basis(B, n)
cols = [[bas.coords(mul(1 << t, e, n, poly)) for t in range(n)] for e in B]
d = np.arange(1 << n, dtype=np.uint32)
lo, hi = d & 1023, d >> 10
C = []
for j in range(n):
    tl = np.zeros(1024, dtype=np.uint32)
    th = np.zeros(1024, dtype=np.uint32)
    for t in range(10):
        tl[1 << t:1 << (t + 1)] = tl[:1 << t] ^ np.uint32(cols[j][t])
        th[1 << t:1 << (t + 1)] = th[:1 << t] ^ np.uint32(cols[j][t + 10])
    C.append(tl[lo] ^ th[hi])


def pats(Imask):
    mask = np.zeros(1 << n, dtype=np.uint32)
    for j in range(n):
        mask |= ((C[j] & np.uint32(~Imask & ((1 << n) - 1))) == 0).astype(np.uint32) << np.uint32(j)
    mask = mask[1:]
    pc = np.zeros_like(mask)
    tmp = mask.copy()
    for _ in range(n):
        pc += tmp & 1
        tmp >>= 1
    return set(np.unique(mask[pc == n // 2]).tolist())


subsets = list(itertools.combinations(range(8), 4))
by_sum = defaultdict(list)
for S in subsets:
    by_sum[gsum(S)].append(S)
print("4-subsets by group sum:", sorted(len(v) for v in by_sum.values()))
ok = True
maxP = 0
seen = set()
for s, group in by_sum.items():
    S0 = group[0]
    P = pats(Jmask(S0))
    pred = {Jmask(S) for S in group}
    other = {Jmask(S) for S in subsets} - pred
    maxP = max(maxP, len(P))
    good = pred <= P and not (P & other)
    ok &= good
    print(f"  class of sum {s}: predicted {len(pred)} patterns among the J_S; exact P(B, J_S0) = {len(P)}; "
          f"predicted contained: {pred <= P}; no J_S of other sums: {not (P & other)}")
print("all predictions confirmed:", ok, "; max P over these U:", maxP)
