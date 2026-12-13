#!/usr/bin/env python3
"""Side project 242, part D: post 20353462 (rectangular m x n, n = m + e). Self-contained.

 D1 m = 1: [v != 0] = 2 E_c [c.v = 1] exactly (n = 2..5).
 D2 full-rank certificate: for every M, P_V[det(MV) = 1] = prod_(i<=m)(1 - 2^-i) if rank M = m, else 0
    ((m, n) = (2,3), (2,4), (3,4), all M and all V); ANF degree of [rank >= j] against D_j = n(m-j+1); rank law.
 D3 e = 1, 2 <= m < 32, exact: first inequality (rigorous log bounds and the post's bound) and the integer test for L(x) < 0
    at x = .90 (m = 2), .85 (m >= 3); the closed form 2^(mL(x)) = (m/mu)^m p_m x^-1 (1 - (1-x)/(x(m-1)))^(xm-1) (mine).
 D4 e = 1, m >= 32: every constant of the analytic chain, exact.
 D5 e >= 2: the successive mass ratio < 1/2 (exact, m < 32, e = 1..3), the price monotonicity and the full average < 1
    (rigorous, m < 32, e = 2..6), the tail bounds, and the uniform .94 bound."""
import itertools, math
from fractions import Fraction as Fr
from math import comb
import numpy as np

def ln_iv(r):
    r = Fr(r); assert r > 0
    if r < 1: lo, hi = ln_iv(1 / r); return (-hi, -lo)
    if r == 1: return (Fr(0), Fr(0))
    y = (r - 1) / (r + 1); y2 = y * y; s = Fr(0); p = y; n = 0
    while True:
        s += p / (2 * n + 1); p *= y2; n += 1
        tail = 2 * p / ((2 * n + 1) * (1 - y2))
        if tail < Fr(1, 10 ** 40) * 2 * s or n > 400: return (2 * s, 2 * s + tail)
LN2 = ln_iv(2)
def log2_up(r): return ln_iv(r)[1] / LN2[0]
def log2_lo(r): return ln_iv(r)[0] / LN2[1]
def exp_up(y):
    s = Fr(0); term = Fr(1)
    for n in range(40): s += term; term = term * y / (n + 1)
    return s + term * 2
def gbin(d, k):
    num = 1; den = 1
    for i in range(k): num *= 2 ** (d - i) - 1; den *= 2 ** (k - i) - 1
    return num // den
def rank_law(m, n):
    out = []
    for r in range(m + 1):
        num = 1; den = 1
        for i in range(r): num *= (2 ** m - 2 ** i) * (2 ** n - 2 ** i); den *= 2 ** r - 2 ** i
        out.append(Fr(num, den * 2 ** (m * n)))
    assert sum(out) == 1; return out
def parity(v):
    p = np.zeros_like(v)
    while v.any(): p ^= v & 1; v = v >> 1
    return p
def anf_degree(tt, nv):
    a = tt.copy()
    for i in range(nv):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    idx = np.nonzero(a)[0]
    if len(idx) == 0: return -1
    pc = np.zeros(len(idx), dtype=np.int64); v = idx.astype(np.int64)
    while v.any(): pc += v & 1; v >>= 1
    return int(pc.max())
def gamma(m):
    g = Fr(1)
    for i in range(1, m + 1): g *= 1 - Fr(1, 2 ** i)
    return g

print("D1: m = 1")
for n in range(2, 6):
    for v in range(1, 1 << n): assert sum(bin(c & v).count("1") & 1 for c in range(1 << n)) * 2 == 1 << n
print("  for every nonzero v in GF(2)^n, exactly half of the c have c.v = 1 (n = 2..5): 2 E_c[c.v = 1] = [v != 0], degree 1, exact cost")

print("D2: full-rank certificate, threshold degrees, rank law")
def gf2_rank(rows_, ncols):
    rows_ = list(rows_); r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows_)) if rows_[i] >> c & 1), None)
        if piv is None: continue
        rows_[r], rows_[piv] = rows_[piv], rows_[r]
        for i in range(len(rows_)):
            if i != r and rows_[i] >> c & 1: rows_[i] ^= rows_[r]
        r += 1
    return r
def det_gf2(Mrows, m):   # Mrows: list of numpy arrays of row bitmasks (m bits), vectorized determinant via elimination
    return (np.array([gf2_rank([int(Mrows[r][t]) for r in range(m)], m) for t in range(len(Mrows[0]))]) == m)
for (m, n) in ((2, 3), (2, 4), (3, 4)):
    NM = 1 << (m * n); g = gamma(m)
    Vs = np.arange(1 << (n * m), dtype=np.int64)
    Vcols = [(Vs >> (c * n)) & ((1 << n) - 1) for c in range(m)]
    ranks = []
    bad = 0
    for Mi in range(NM):
        Mrows = [(Mi >> (r * n)) & ((1 << n) - 1) for r in range(m)]
        rk = gf2_rank(Mrows, n); ranks.append(rk)
        # (MV)[r][c] = parity(M_r & V_c); build rows of MV as m-bit masks
        MVrows = [sum(parity(Vcols[c] & Mrows[r]) << c for c in range(m)) for r in range(m)]
        if m == 2: det = (((MVrows[0] & 1) & (MVrows[1] >> 1 & 1)) ^ ((MVrows[0] >> 1 & 1) & (MVrows[1] & 1)))
        else:
            e_ = [[(MVrows[r] >> c) & 1 for c in range(3)] for r in range(3)]
            det = (e_[0][0] & e_[1][1] & e_[2][2]) ^ (e_[0][0] & e_[1][2] & e_[2][1]) ^ (e_[0][1] & e_[1][0] & e_[2][2]) ^ \
                  (e_[0][1] & e_[1][2] & e_[2][0]) ^ (e_[0][2] & e_[1][0] & e_[2][1]) ^ (e_[0][2] & e_[1][1] & e_[2][0])
        frac = Fr(int(det.sum()), len(Vs))
        if frac != (g if rk == m else 0): bad += 1
    ranks = np.array(ranks)
    law = rank_law(m, n); assert all(np.count_nonzero(ranks == r) == law[r] * NM for r in range(m + 1))
    degs = [anf_degree((ranks >= j).astype(np.uint8), m * n) for j in range(1, m + 1)]
    assert bad == 0 and all(degs[j - 1] <= n * (m - j + 1) for j in range(1, m + 1))
    print(f"  ({m}x{n}): P_V[det(MV)=1] = gamma_m = {g} iff full rank, else 0, for all {NM} M (mismatches {bad}); rank law matches; "
          f"ANF degree of [rank >= j]: {degs} vs D_j = {[n * (m - j + 1) for j in range(1, m + 1)]}")

def H2(z): return -z * math.log2(z) - (1 - z) * math.log2(1 - z) if 0 < z < 1 else 0.0
def U(v, w): return Fr(v ** v, w ** w * (v - w) ** (v - w))

print("D3: e = 1, 2 <= m < 32")
worst = (0, 0); worst_post = (0, 0); rows = []
for m in range(2, 32):
    n = m + 1; law = rank_law(m, n); p = [None] + [sum(law[j:]) for j in range(1, m + 1)]; mu = sum(p[1:])
    D = [None] + [n * (m - j + 1) for j in range(1, m + 1)]
    c_up = [None] + [D[j] * log2_up(1 / p[j]) for j in range(1, m)] + [Fr(m)]
    c_post = [None] + [D[j] * ((1 - p[j]) + (1 - p[j]) ** 2 / (2 * p[j])) / Fr(693, 1000) for j in range(1, m)] + [Fr(m)]
    Bof = lambda c: max(sum(c[1:r + 1]) / r for r in range(1, m))
    a, q = (9, 10) if m == 2 else (17, 20); x = Fr(a, q)
    F_up = x + (1 - x / m) * Bof(c_up); F_post = x + (1 - x / m) * Bof(c_post)
    assert F_up < 1 and F_post < 1
    lhs = Fr(m) ** (a * m) * Fr(m - 1) ** ((q - a) * m) * p[m] ** q * U(m, 1) ** q; rhs = mu ** (m * q) * U(a * m, q)
    assert lhs < rhs
    Lval = (math.log(lhs.numerator) - math.log(lhs.denominator) - math.log(rhs.numerator) + math.log(rhs.denominator)) / math.log(2) / (m * q)
    xf = a / q
    closed = m * math.log2(m / float(mu)) + math.log2(float(p[m])) - math.log2(xf) + (xf * m - 1) * math.log2(1 - (1 - xf) / (xf * (m - 1)))
    assert abs(closed / m - Lval) < 1e-9
    worst = max(worst, (F_up, m)); worst_post = max(worst_post, (F_post, m))
    rows.append((m, xf, float(mu), float(F_up), float(F_post), Lval))
for r in rows:
    if r[0] in (2, 3, 4, 8, 16, 31): print(f"  m = {r[0]:2d}: x = {r[1]:.2f}, mu = {r[2]:.5f}, first expression <= {r[3]:.5f} (post's bound {r[4]:.5f}), L(x) = {r[5]:.5f}")
print(f"  all 30 pass both; largest first expression {float(worst[0]):.5f} (m = {worst[1]}), post's bound {float(worst_post[0]):.5f} (m = {worst_post[1]}); largest L = {max(r[5] for r in rows):.5f}")
assert worst_post[0] < Fr(981, 1000)

print("D4: e = 1, m >= 32 chain (exact)")
P = Fr(1)
for s in range(2, 12): P *= 1 - Fr(1, 2 ** s)
Plo = P * (1 - Fr(1, 2 ** 11)); assert Fr(577, 1000) < Plo and P < Fr(58, 100)
for m in range(2, 41):
    law = rank_law(m, m + 1)
    assert law[m] == math.prod(1 - Fr(1, 2 ** s) for s in range(2, m + 2))
    assert law[m] + law[m - 1] == law[m] * (1 + Fr(2, 3) * (1 - Fr(1, 2 ** m)))
    for k in range(1, m + 1): assert gbin(m, k) * Fr(1, 2 ** ((m + 1) * k)) <= 4 * Fr(1, 2 ** (k * (k + 1)))
pm1_lo = Fr(577, 1000) * (1 + Fr(2, 3) * (1 - Fr(1, 2 ** 32))); assert pm1_lo > Fr(96, 100)
Enull = (1 - Fr(577, 1000)) + (1 - Fr(96, 100)) + 4 * Fr(1, 2 ** 12) / (1 - Fr(1, 2 ** 8)); assert Enull < Fr(47, 100)
assert 100 ** 2000 < 2 ** 118 * 96 ** 2000                       # 2 log2(1/.96) < .118
s3 = 12 * Fr(1, 2 ** 12) / (1 - Fr(4, 3) / 2 ** 8)              # sum_{k>=3} 4k 2^(-k(k+1))
k3 = s3 / (Fr(693, 1000) * (1 - Fr(4, 4096))); assert k3 < Fr(5, 1000)
first32 = Fr(85, 100) + (1 - Fr(85, 100) / 32) * max(Fr(123, 1000) * 33 / 31, Fr(10, 1000) * 33 / 32); assert first32 < 1
final32 = exp_up(Fr(47, 100) * 32 / (32 - Fr(47, 100)) - Fr(15, 100)) * Fr(58, 100) / (Fr(85, 100) - Fr(1, 32)); assert final32 < 1
print(f"  .577 < {float(Plo):.6f} <= p_m <= {float(P):.6f} < .58 (product over s = 2..m+1); p_(m-1) = p_m (1 + (2/3)(1 - 2^-m)) exactly (m <= 40), > {float(pm1_lo):.5f} > .96; "
      f"union bound 4*2^(-k(k+1)) holds (m <= 40); E[left nullity] < {float(Enull):.5f} < .47")
print(f"  2 log2(1/.96) < .118 (exact; true {2 * math.log2(1 / .96):.5f}); k >= 3 sum/n < {float(k3):.5f} < .005; first expression at m = 32 <= {float(first32):.5f} < 1 (decreasing in m); "
      f"final bound at m = 32 <= {float(final32):.5f} < 1 (decreasing in m)")

print("D5: e >= 2")
for e in (1, 2, 3):
    for m in range(2, 32):
        n = m + e; law = rank_law(m, n)
        for k in range(1, m):          # P[K = k+1]/P[K = k] = law[m-k-1]/law[m-k]
            ratio = law[m - k - 1] / law[m - k]
            assert ratio == Fr(2 ** (m - k) - 1, (2 ** (k + 1) - 1) * (2 ** n - 2 ** (m - k - 1))) and ratio < Fr(1, 2)
print("  mass ratio P[K=k+1]/P[K=k] = (2^(m-k)-1)/((2^(k+1)-1)(2^n - 2^(m-k-1))) < 1/2 exactly for all k >= 1, 2 <= m < 32, e = 1, 2, 3")
mx = {}
for e in range(2, 7):
    worst_e = (0, 0)
    for m in range(2, 32):
        n = m + e; law = rank_law(m, n); p = [None] + [sum(law[j:]) for j in range(1, m + 1)]
        z = [None] + [1 - p[m - k + 1] for k in range(1, m + 1)]       # z[k] = P[K >= k]
        assert z[1] <= Fr(1, 2 ** e) and all(z[k] <= 4 * Fr(1, 2 ** (k * (k + e))) for k in range(2, m + 1))
        c_up = [None] + [n * (m - j + 1) * log2_up(1 / p[j]) for j in range(1, m + 1)]
        c_lo = [None] + [n * (m - j + 1) * log2_lo(1 / p[j]) for j in range(1, m + 1)]
        mono = all(c_up[j] <= c_lo[j + 1] for j in range(1, m) if c_up[j] > Fr(1, 10 ** 30))
        full = sum(c_up[1:]) / m
        prefmax = max(sum(c_up[1:r + 1]) / r for r in range(1, m + 1))
        assert mono and full < 1 and prefmax == full
        worst_e = max(worst_e, (full, m))
    mx[e] = worst_e
print("  prices c_j = n(m-j+1) log2(1/p_j) nondecreasing in j, largest prefix average = full average < 1 (rigorous; m < 32): "
      + "; ".join(f"e = {e}: max {float(v[0]):.4f} (m = {v[1]})" for e, v in mx.items()))
g = (Fr(1, 4) + Fr(1, 16) / (2 * Fr(3, 4))) / Fr(693, 1000); assert g < Fr(421, 1000)
s2 = 8 * Fr(1, 2 ** 8) + 12 * Fr(1, 2 ** 15) / (1 - Fr(5, 4) / 2 ** 9)     # sum_{k>=2} 4k 2^(-k(k+2))
bound = 2 * (Fr(421, 1000) + s2 / (Fr(693, 1000) * (1 - Fr(4, 256)))); assert bound < Fr(94, 100)
assert all((m + e) * 2 ** 2 <= 2 * m * 2 ** e for e in range(2, 30) for m in range(2, 200))
print(f"  (z + z^2/(2(1-z)))/.693 at z = 1/4 is {float(g):.5f} < .421; uniform bound 2(.421 + sum) = {float(bound):.5f} < .94; prefactor (m+e)/m 2^(2-e) <= 2 for m >= 2, e >= 2")
print("D: all checks passed")
