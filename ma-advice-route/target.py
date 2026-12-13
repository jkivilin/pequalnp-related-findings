#!/usr/bin/env python3
"""Project 235, addendum (post 20352267): the tensor target T, exact small computations (self-contained).

Raw model over GF(2): b blocks of 4 bits (a 2x2 matrix each); T = {every block nonzero, exactly 4b/7 blocks invertible}.
 T1  Density of T = A_b * P[Bin(b, 4/7) = 4b/7] with A_b = (21/16)^b 2^(-4b/7): exact fractions for b = 7, 14, 21, 28.
 T2  Single block: every affine support has weight average <= (1+u)/2 for weights (0, 1, u) on (zero, rank one, invertible),
     u >= 1 (all 32 affine functions, exact, several u); the separate-cap exponent at u = 4/3; 24 coordinate squares, each
     point on 6 of them.
 T3  PRODUCT supports with TOTAL degree <= b: f = prod_i g_i(M_i), sum deg g_i <= b.  All 65536 functions g on a block are
     classified by (degree, #zero, #rank-one, #invertible in the support).  The best exponential rate
         max over mixtures with mean degree <= 1 of  lim (1/b) log2 (|S n T| / |S|)
       = min_{t > 0, lam >= 0} [ max_types ( log2((r + e t)/s) - lam d ) + lam - (4/7) log2 t ]
     is computed, with the block types that attain it.  (Pure products of linear forms give -KL(4/7 || 1/2) = -0.01477.)
 T4  Exact ratios |S n T| / |S| for b = 7 and b = 14 over all multisets of the best block types with total degree <= b,
     against the separate-cap bound ((1+u)/2)^b u^(-4b/7) at u = 4/3.
 T5  A non-product family: selecting the residue of N = #invertible blocks by the elementary symmetric polynomials
     e_{2^a}(det_1..det_b) (degree 2^(a+1)), combined with linear forms on a fraction lam of the blocks: the exact
     ratio for b = 14, 28 by dynamic programming."""
import itertools, math
from fractions import Fraction as Fr
from math import comb, log2
import numpy as np
def rk(m): a, b_, c, d = m & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1; return 2 if (a * d + b_ * c) & 1 else (1 if m else 0)
RK = [rk(m) for m in range(16)]
# ---------- T1
print("T1:")
for b in (7, 14, 21, 28):
    k = 4 * b // 7; dens = Fr(comb(b, k) * 6 ** k * 9 ** (b - k), 16 ** b); A = Fr(21, 16) ** b / 2 ** k; binp = Fr(comb(b, k) * 4 ** k * 3 ** (b - k), 7 ** b); assert dens == A * binp
    print(f"  b = {b}: density of T = {float(dens):.3e} = A_b * P[Bin = 4b/7] exactly; A_b = {float(A):.3e}; A_b / density = {float(1 / binp):.2f} (sqrt(b) = {math.sqrt(b):.2f}); rate A_b^(1/b) = {float(A) ** (1 / b):.5f}")
# ---------- T2
ok = True
for uu in (Fr(1), Fr(4, 3), Fr(2), Fr(5)):
    w = [Fr(0), Fr(1), uu]
    for lin in range(16):
        for c in (0, 1):
            S = [m for m in range(16) if (bin(m & lin).count("1") + c) & 1]
            if S: ok &= sum(w[RK[m]] for m in S) <= (1 + uu) / 2 * len(S)
u = 4 / 3; sq = [(i, j, rest) for i in range(4) for j in range(i + 1, 4) for rest in range(4)]
print(f"T2: affine supports on one block have weight average <= (1+u)/2 for u in {{1, 4/3, 2, 5}}: {ok}; separate-cap bound per block ((1+u)/2) u^(-4/7) at u = 4/3: {(1 + u) / 2 * u ** (-4 / 7):.6f} = 2^({log2((1 + u) / 2 * u ** (-4 / 7)):.5f}); KL(4/7 || 1/2) = {(4 / 7) * log2(8 / 7) + (3 / 7) * log2(6 / 7):.5f} bits; coordinate squares: {len(sq)}, each point lies on {comb(4, 2)}")
assert ok
# ---------- T3
def anf_degree(tt):
    a = tt
    for i in range(4):
        step = 1 << i; mask = sum(1 << x for x in range(16) if not (x >> i) & 1); a ^= (a & mask) << step
    return max((bin(x).count("1") for x in range(16) if (a >> x) & 1), default=-1)
types = {}
for tt in range(1, 1 << 16):
    d = anf_degree(tt); z = tt & 1; r = sum(1 for m in range(1, 16) if (tt >> m) & 1 and RK[m] == 1); e = sum(1 for m in range(16) if (tt >> m) & 1 and RK[m] == 2)
    types.setdefault((d, z, r, e), tt)
T = sorted(types); arr = np.array(T, dtype=float); dD, zZ, rR, eE = arr[:, 0], arr[:, 1], arr[:, 2], arr[:, 3]; sS = zZ + rR + eE
def G(theta, lam):
    t = 2.0 ** theta
    with np.errstate(divide="ignore"): v = np.log2((rR + eE * t) / sS) - lam * dD
    return float(v.max()) + lam - (4 / 7) * theta, int(v.argmax())
best = (9.9, None)
for theta in np.linspace(-2, 3, 501):
    for lam in np.linspace(0, 3, 601):
        g, _ = G(theta, lam)
        if g < best[0]: best = (g, (theta, lam))
th0, la0 = best[1]
for scale in (0.01, 0.001, 0.0001):
    for theta in np.linspace(th0 - 5 * scale, th0 + 5 * scale, 101):
        for lam in np.linspace(max(0, la0 - 5 * scale), la0 + 5 * scale, 101):
            g, _ = G(theta, lam)
            if g < best[0]: best = (g, (theta, lam))
    th0, la0 = best[1]
rate = best[0]; t0 = 2.0 ** th0
with np.errstate(divide="ignore"): vals = np.log2((rR + eE * t0) / sS) - la0 * dD
active = [T[i] for i in np.argsort(-vals)[:8]]
print(f"T3: {len(T)} block types (degree, zero in support, #rank-one, #invertible). Best product rate with mean degree <= 1: {rate:.5f} bits per block at t = {t0:.4f}, degree price lam = {la0:.4f}")
print("    types nearest the optimum (degree, zero, rank-one, invertible : slack): " + "; ".join(f"{T[i]}: {vals.max() - vals[i]:.4f}" for i in np.argsort(-vals)[:8]))
lin_rate = -((4 / 7) * log2(8 / 7) + (3 / 7) * log2(6 / 7)); print(f"    pure linear products: {lin_rate:.5f}; so products with mixed degrees do {'better' if rate > lin_rate + 1e-6 else 'no better'}; the rate is {'negative: every product support has exponentially small ratio' if rate < -1e-6 else 'NOT negative'}")
# ---------- T4
def exact_ratio(blocks, b):
    k = 4 * b // 7; poly = [Fr(1)]
    for (d, z, r, e) in blocks:
        s = z + r + e; new = [Fr(0)] * (len(poly) + 1)
        for i, c in enumerate(poly): new[i] += c * Fr(r, s); new[i + 1] += c * Fr(e, s)
        poly = new
    return poly[k]
cand = active[:6]
for b in (7, 14):
    bestb = (Fr(0), None)
    for combo in itertools.combinations_with_replacement(range(len(cand)), b):
        blocks = [cand[i] for i in combo]
        if sum(x[0] for x in blocks) > b: continue
        r_ = exact_ratio(blocks, b)
        if r_ > bestb[0]: bestb = (r_, blocks)
    lin = exact_ratio([(1, 0, 4, 4)] * b, b); cnt = {}
    for x in bestb[1]: cnt[x] = cnt.get(x, 0) + 1
    print(f"T4: b = {b}: best product ratio |S n T|/|S| = {float(bestb[0]):.5f} with blocks {cnt}; all-linear product: {float(lin):.5f}; separate-cap bound (7/6)^b (3/4)^(4b/7) = {(7 / 6) ** b * 0.75 ** (4 * b / 7):.5f}")
# ---------- T5
def symmetric_family(b):
    k = 4 * b // 7; out = []
    for nlin in range(0, b + 1):
        budget = b - nlin; m = 0
        while 2 ** (m + 2) - 2 <= budget: m += 1          # bits 0..m-1 of N cost sum_{a<m} 2^(a+1) = 2^(m+1) - 2
        mod = 2 ** m; nfree = b - nlin
        # joint law of (N, all nonzero) : linear blocks: invertible w.p. 1/2, never zero; free blocks: zero 1/16, rank one 9/16, invertible 6/16
        dist_all = [Fr(0)] * (b + 1); dist_nz = [Fr(0)] * (b + 1)
        for i in range(nlin + 1):
            pl = Fr(comb(nlin, i), 2 ** nlin)
            for j in range(nfree + 1):
                dist_all[i + j] += pl * comb(nfree, j) * Fr(6, 16) ** j * Fr(10, 16) ** (nfree - j); dist_nz[i + j] += pl * comb(nfree, j) * Fr(6, 16) ** j * Fr(9, 16) ** (nfree - j)
        den = sum(dist_all[n] for n in range(b + 1) if n % mod == k % mod); out.append((dist_nz[k] / den, nlin, mod))
    return max(out), out
for b in (14, 28, 56):
    (bestr, nlin, mod), allr = symmetric_family(b); print(f"T5: b = {b}: residue selector on N plus linear forms: best ratio {float(bestr):.3e} = 2^({log2(float(bestr)) / b:.4f} b) at {nlin} linear blocks, modulus {mod}; all-linear (no selector): 2^({log2(float(allr[b][0])) / b:.4f} b)")
