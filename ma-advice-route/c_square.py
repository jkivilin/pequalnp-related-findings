#!/usr/bin/env python3
"""Side project 242, part C: post 20353424 (all fixed square sizes m). Self-contained.

 C1 Gaussian binomials [d,k]_2 are odd for 0 <= k <= d <= 64.
 C2 m = 2, 3, 4, all matrices: [nullity >= k] = (number of k-spaces inside ker M) mod 2; ANF degree of [rank >= j]
    against D_j = m(m-j+1); the closed rank law against enumeration.
 C3 2 <= m < 32, exact rationals: p_j; c_j with two rigorous log upper bounds (the post's (q + q^2/(2p))/.693 and an
    atanh series with tail bound); B; the first inequality x + (1 - x/m)B < 1; the second via the post's integer test
    m^(am) (m-1)^((q-a)m) p_m^q U(m,1)^q < mu^(mq) U(am,q).
 C4 m >= 32: every constant of the analytic chain, exact; the closed form
    2^(mL(1/2)) = (m/mu)^m 2 p_m ((m-2)/(m-1))^((m-2)/2) (mine) checked against L for m < 32.
 C5 (float, exploratory) ensembles where no x satisfies both inequalities: i.i.d. Bernoulli(rho) entries, uniform
    upper-triangular, uniform symmetric; with the post's prices and with the extra exact price c'_j = j (mine)."""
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
def log2_up(r): return ln_iv(r)[1] / LN2[0]      # rigorous upper bound of log2 r for r >= 1
def log2_lo(r): return ln_iv(r)[0] / LN2[1]
def exp_up(y):   # rigorous upper bound of e^y for rational 0 <= y <= 1
    s = Fr(0); term = Fr(1)
    for n in range(40): s += term; term = term * y / (n + 1)
    return s + term * 2

print("C1: Gaussian binomial parity")
def gbin(d, k):
    num = 1; den = 1
    for i in range(k): num *= 2 ** (d - i) - 1; den *= 2 ** (k - i) - 1
    assert num % den == 0; return num // den
assert all(gbin(d, k) % 2 == 1 for d in range(65) for k in range(d + 1))
print("  [d,k]_2 = prod_(i<k) (2^(d-i) - 1)/(2^(k-i) - 1) is odd for all 0 <= k <= d <= 64 (quotient of odd integers)")

print("C2: kernel-subspace parity and threshold degrees (all matrices)")
def anf_degree(tt, n):
    a = tt.copy()
    for i in range(n):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    idx = np.nonzero(a)[0]
    if len(idx) == 0: return -1
    pc = np.zeros(len(idx), dtype=np.int64); v = idx.astype(np.int64)
    while v.any(): pc += v & 1; v >>= 1
    return int(pc.max())
def rank_law(m):   # exact P[rank = r] for uniform m x m
    out = []
    for r in range(m + 1):
        num = 1; den = 1
        for i in range(r): num *= (2 ** m - 2 ** i) ** 2; den *= 2 ** r - 2 ** i
        out.append(Fr(num, den * 2 ** (m * m)))
    assert sum(out) == 1; return out
def parity(v):
    p = np.zeros_like(v)
    while v.any(): p ^= v & 1; v = v >> 1
    return p
actual_deg = {}
for m in (2, 3, 4):
    N = 1 << (m * m); Ms = np.arange(N, dtype=np.int64)
    rows = [(Ms >> (r * m)) & ((1 << m) - 1) for r in range(m)]
    ker = {}
    for v in range(1 << m): ker[v] = np.all(np.array([parity(rows[r] & v) == 0 for r in range(m)]), axis=0)
    kdim = np.zeros(N, dtype=np.int64)
    for v in range(1, 1 << m): kdim += ker[v]
    nullity = np.round(np.log2(kdim + 1)).astype(np.int64); rank = m - nullity
    law = rank_law(m)
    assert all(np.count_nonzero(rank == r) == law[r] * N for r in range(m + 1))
    for k in range(1, m + 1):
        spaces = set()
        for basis in itertools.combinations(range(1, 1 << m), k):
            span = {0}
            for bv in basis: span |= {s ^ bv for s in span}
            if len(span) == 1 << k: spaces.add(frozenset(span))
        assert len(spaces) == gbin(m, k)
        cnt = np.zeros(N, dtype=np.int64)
        for sp in spaces:
            ins = np.ones(N, dtype=bool)
            for v in sp:
                if v: ins &= ker[v]
            cnt += ins
        assert np.array_equal(cnt & 1, (nullity >= k).astype(np.int64))
    degs = []
    for j in range(1, m + 1):
        d = anf_degree((rank >= j).astype(np.uint8), m * m); degs.append(d); assert d <= m * (m - j + 1)
    actual_deg[m] = degs
    print(f"  m = {m}: parity identity holds for k = 1..{m} on all {N} matrices; rank law matches; ANF degree of [rank >= j], j = 1..{m}: {degs} vs D_j = {[m * (m - j + 1) for j in range(1, m + 1)]}")

print("C3: rational checks for 2 <= m < 32")
XQ = {2: (18, 25), 3: (3, 5), 4: (11, 20)}
def U(v, w): return Fr(v ** v, w ** w * (v - w) ** (v - w))
worst_first = (0, None); worst_first_post = (0, None); rows = []
for m in range(2, 32):
    law = rank_law(m); p = [None] + [sum(law[j:]) for j in range(1, m + 1)]   # p[j] = P[rank >= j]
    mu = sum(p[1:]); D = [None] + [m * (m - j + 1) for j in range(1, m + 1)]
    c_post = [None] + [D[j] * ((1 - p[j]) + (1 - p[j]) ** 2 / (2 * p[j])) / Fr(693, 1000) for j in range(1, m)] + [Fr(m)]
    c_mine = [None] + [D[j] * log2_up(1 / p[j]) for j in range(1, m)] + [Fr(m)]
    c_lo = [None] + [D[j] * log2_lo(1 / p[j]) for j in range(1, m)] + [Fr(m)]
    def Bof(c): return max(sum(c[1:r + 1]) / r for r in range(1, m))
    a, q = XQ.get(m, (1, 2)); x = Fr(a, q)
    F_post = x + (1 - x / m) * Bof(c_post); F_mine = x + (1 - x / m) * Bof(c_mine); F_lo = x + (1 - x / m) * Bof(c_lo)
    assert F_mine < 1 and F_post < 1 and F_lo <= F_mine <= F_post
    lhs = Fr(m) ** (a * m) * Fr(m - 1) ** ((q - a) * m) * p[m] ** q * U(m, 1) ** q; rhs = mu ** (m * q) * U(a * m, q)
    assert lhs < rhs
    Lval = (math.log(lhs.numerator) - math.log(lhs.denominator) - math.log(rhs.numerator) + math.log(rhs.denominator)) / math.log(2) / (m * q)
    xf = a / q
    def H2(z): return -z * math.log2(z) - (1 - z) * math.log2(1 - z) if 0 < z < 1 else 0.0
    Ldirect = xf * math.log2(m) + (1 - xf) * math.log2(m - 1) - math.log2(float(mu)) + math.log2(float(p[m])) / m + H2(1 / m) - xf * H2(1 / (m * xf))
    assert abs(Lval - Ldirect) < 1e-9
    if (a, q) == (1, 2):   # closed form of 2^(mL(1/2)) (mine)
        closed = m * math.log2(m / float(mu)) + math.log2(2 * float(p[m])) + (m - 2) / 2 * math.log2((m - 2) / (m - 1))
        assert abs(closed / m - Ldirect) < 1e-9
    if F_mine > worst_first[0]: worst_first = (F_mine, m)
    if F_post > worst_first_post[0]: worst_first_post = (F_post, m)
    rows.append((m, float(x), float(mu), float(Bof(c_mine)), float(F_lo), float(F_mine), float(F_post), Lval))
for r in rows:
    if r[0] in (2, 3, 4, 5, 6, 8, 12, 16, 24, 31):
        print(f"  m = {r[0]:2d}: x = {r[1]:.2f}, mu = {r[2]:.5f}, B = {r[3]:.5f}; first expression {r[4]:.5f} (rigorous interval upper {r[5]:.5f}, post's bound {r[6]:.5f}); L(x) = {r[7]:.5f}")
print(f"  all 30 cases pass both; largest first expression: rigorous {float(worst_first[0]):.5f} (m = {worst_first[1]}), with the post's log bound {float(worst_first_post[0]):.5f} (m = {worst_first_post[1]}); "
      f"largest L(x) = {max(r[7] for r in rows):.5f} (m = {max(rows, key=lambda r: r[7])[0]})")
assert worst_first_post[0] < Fr(977, 1000)

print("C4: the m >= 32 chain (exact)")
P10 = Fr(1)
for i in range(1, 11): P10 *= 1 - Fr(1, 2 ** i)
Glo = P10 * (1 - Fr(1, 2 ** 10))
assert Fr(288, 1000) < Glo and P10 < Fr(29, 100)
for m in range(2, 41):
    law = rank_law(m); pm = law[m]; pm1 = law[m] + law[m - 1]
    assert pm1 == (3 - Fr(2, 2 ** m)) * pm
    for k in range(1, m + 1): assert gbin(m, k) <= 4 * 2 ** (k * (m - k))
pm1_lo = (3 - Fr(1, 2 ** 31)) * Fr(288, 1000); assert pm1_lo > Fr(863, 1000)
tail3 = 4 * Fr(1, 2 ** 9) / (1 - Fr(1, 2 ** 7))      # sum_{k>=3} 4 2^(-k^2)
Enull = (1 - Fr(288, 1000)) + (1 - Fr(863, 1000)) + tail3; assert Enull < Fr(9, 10)
assert 1000 ** 2000 < 2 ** 426 * 863 ** 2000                 # 2 log2(1/.863) < .426
s3 = 12 * Fr(1, 2 ** 9) / (1 - Fr(4, 3) / 128)               # sum_{k>=3} 4k 2^(-k^2)
k3 = s3 / (Fr(693, 1000) * (1 - Fr(4, 512))); assert k3 < Fr(35, 1000)
assert Fr(693, 1000) < LN2[0]
short32 = 4 * 32 ** 2 * Fr(1, 2 ** 256) / (Fr(693, 1000) * (1 - Fr(4, 512)))
Bbound = lambda m: max(Fr(461, 1000) * m / (m - 1), Fr(70, 1000), short32)
first32 = Fr(1, 2) + (1 - Fr(1, 64)) * Bbound(32); assert first32 < 1
y = Fr(9, 10) * 32 / (32 - Fr(9, 10)) - Fr(1, 2)
final32 = exp_up(y) * Fr(29, 100) / (Fr(1, 2) - Fr(1, 32)); assert final32 < 1
print(f"  .288 < {float(Glo):.6f} <= p_m <= {float(P10):.6f} < .29; p_(m-1) = (3 - 2^(1-m)) p_m exactly (m <= 40), > {float(pm1_lo):.5f} > .863; "
      f"[m,k]_2 <= 4*2^(k(m-k)) (m <= 40); E[nullity] < {float(Enull):.5f} < .9")
print(f"  k = 2 price/m: 2 log2(1/.863) < .426 (exact); k >= 3 sum/m < {float(k3):.5f} < .035; first expression at m = 32: <= {float(first32):.5f} < 1 (decreasing in m); "
      f"final bound at m = 32: <= {float(final32):.5f} < 1 (decreasing in m)")
print("  note: with the post's series log bound in place of the exact log, 2 log2(1/.863) would be bounded by "
      f"{float(2 * (Fr(137, 1000) + Fr(137, 1000) ** 2 / (2 * Fr(863, 1000))) / Fr(693, 1000)):.5f} > .426; the chain needs the exact log there (true value {2 * math.log2(1 / 0.863):.5f})")

print("C5 (float): ensembles where no x satisfies both inequalities")
def H2(z): return -z * math.log2(z) - (1 - z) * math.log2(1 - z) if 0 < z < 1 else 0.0
def gf2_rank(rows_, m):
    rows_ = list(rows_); r = 0
    for c in range(m):
        piv = next((i for i in range(r, len(rows_)) if rows_[i] >> c & 1), None)
        if piv is None: continue
        rows_[r], rows_[piv] = rows_[piv], rows_[r]
        for i in range(len(rows_)):
            if i != r and rows_[i] >> c & 1: rows_[i] ^= rows_[r]
        r += 1
    return r
def ensemble(m, kind):
    """returns list of (rank, weight-function-of-rho or prob) and the variable map for degrees"""
    cells = [(i, j) for i in range(m) for j in range(m)]
    if kind == "upper": free = [(i, j) for (i, j) in cells if i <= j]
    elif kind == "sym": free = [(i, j) for (i, j) in cells if i <= j]
    else: free = cells
    n = len(free); out = []
    for bits in range(1 << n):
        val = {free[t]: bits >> t & 1 for t in range(n)}
        if kind == "sym": val.update({(j, i): val[(i, j)] for (i, j) in free})
        rws = [sum(val.get((i, j), 0) << j for j in range(m)) for i in range(m)]
        out.append((gf2_rank(rws, m), bin(bits).count("1")))
    return n, out
def feasible(m, probs_ge, D, extra_price=False):
    """probs_ge[j] = P[rank >= j]; returns (x_lo, x_hi, B): L(x) < 0 iff x > x_lo; first ineq iff x < x_hi"""
    p = probs_ge; mu = sum(p[1:])
    c = [None] + [D[j] * math.log2(1 / p[j]) if p[j] > 0 else math.inf for j in range(1, m)] + [m]
    if extra_price: c = [None] + [min(c[j], j) for j in range(1, m + 1)]
    B = max(sum(c[1:r + 1]) / r for r in range(1, m))
    x_hi = (1 - B) / (1 - B / m) if B < 1 else -math.inf
    if p[m] <= 0: return math.inf, x_hi, B
    def L(x): return x * math.log2(m) + (1 - x) * (math.log2(m - 1) if m > 1 else 0) - math.log2(mu) + math.log2(p[m]) / m + H2(1 / m) - x * H2(1 / (m * x))
    if L(1.0) >= 0: return math.inf, x_hi, B
    lo, hi = 1 / m, 1.0
    if L(lo) < 0: return lo, x_hi, B
    for _ in range(60):
        mid = (lo + hi) / 2
        if L(mid) < 0: hi = mid
        else: lo = mid
    return hi, x_hi, B
for m in (2, 3):
    n, ens = ensemble(m, "bern")
    D = [None] + [actual_deg[m][j - 1] for j in range(1, m + 1)]
    for extra in (False, True):
        okr = []
        for rho in np.arange(0.01, 1.0, 0.01):
            w = np.array([rho ** k * (1 - rho) ** (n - k) for (_, k) in ens]); rk = np.array([r for (r, _) in ens])
            pge = [None] + [float(w[rk >= j].sum()) for j in range(1, m + 1)]
            xl, xh, B = feasible(m, pge, D, extra)
            if xl < min(xh, 1.0): okr.append(round(float(rho), 2))
        print(f"  Bernoulli(rho) entries, m = {m}{', prices min(c_j, j)' if extra else ''}: a common x exists for rho in "
              f"[{min(okr) if okr else None}, {max(okr) if okr else None}] ({len(okr)} of 99 grid points, contiguous: {okr == [round(0.01 * i, 2) for i in range(round(min(okr) * 100), round(max(okr) * 100) + 1)] if okr else None})")
for kind in ("upper", "sym"):
    for m in (2, 3, 4):
        n, ens = ensemble(m, kind)
        rk = np.array([r for (r, _) in ens]); N = len(ens)
        # actual ANF degrees of the threshold bits in this parametrization
        tt_idx = np.arange(N)
        D = [None] + [max(anf_degree((rk >= j).astype(np.uint8), n), 0) for j in range(1, m + 1)]
        pge = [None] + [float(np.count_nonzero(rk >= j)) / N for j in range(1, m + 1)]
        xl, xh, B = feasible(m, pge, D)
        xl2, xh2, B2 = feasible(m, pge, D, True)
        print(f"  uniform {kind} {m}x{m} ({n} bits): P[rank >= j] = {[round(v, 4) for v in pge[1:]]}, threshold degrees {D[1:]}, B = {B:.4f}; "
              f"L(x) < 0 needs x > {xl:.4f}, first needs x < {xh:.4f}: {'FAILS' if xl >= min(xh, 1) else 'ok'}"
              f"{'' if (xl2, xh2) == (xl, xh) else f'; with min(c_j, j): x > {xl2:.4f}, x < {xh2:.4f}'}")
print("C: all checks passed")
