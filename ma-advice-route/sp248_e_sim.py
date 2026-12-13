#!/usr/bin/env python3
"""Side project 248, item (7) and (mine) illustrations, float only.
(A) 20354591's adaptive process exactly as stated (rules 1/2/3 at s <= 0, 0 < s < 30, s >= 30; start
    s = -.0005 b; increments c_i - .999): backward DP for the normalized mass V_b(s0) of the expanded tree
    (abstract prices, i.e. before the scalar hashing overheads).
(B) The best adaptive tree for the 3x3 threshold menu of 20354785 (prices .137, 1.55, 3 and the constant),
    by DP over (blocks left, remaining price budget) with all vertex rules; compare with the exact LP of
    d_theorem_big.py at small b and extend to larger b."""
import itertools
import math
import time

import numpy as np

# ---------------- (A) ----------------
mu = 117 / 64
rules = {  # (increment in thousandths, mass)
    1: [(3000 - 999, 8 / 117), (1425 - 999, 12.5 / 117), (1069 - 999, 37.5 / 117), (494 - 999, 59 / 117)],
    2: [(137 - 999, 63 / 117), (3000 - 999, 8 / 117), (1069 - 999, 50 / 117)],
    3: [(-999, 192 / 117)],
}
# Cramer root of rule 1 (mass one): sum m 2^(lam D) = 1, lam > 0
f1 = lambda lam: sum(m * 2 ** (lam * d / 1000) for d, m in rules[1])
lo, hi = 1e-6, 5.0
for _ in range(200):
    mid = (lo + hi) / 2
    if f1(mid) < 1:
        lo = mid
    else:
        hi = mid
lam_star = lo
drift = sum(m * d / 1000 for d, m in rules[1])
print(f"(A) rule 1: drift {drift:.5f} per block, Cramer root lambda* = {lam_star:.5f} "
      f"-> predicted decay of V_b - 1 ~ 2^(-{lam_star * 0.0005:.2e} b)")

BMAX = 200000
W = 100000 + 260000          # lattice from -W to TOP (thousandths)
TOP = 32001
s = np.arange(-W, TOP + 1)
PADL, PADH = 3000, 3000
i0 = W                                # index of s = 0
i30 = W + 30000                       # index of s = 30 (thousandths 30000)
V = np.ones(len(s))
record = {}
want = set([2000, 10000, 20000, 40000, 60000, 80000, 100000, 120000, 140000, 160000, 180000, 200000])
t0 = time.time()
for k in range(1, BMAX + 1):
    Vp = np.concatenate([np.ones(PADL), V, np.full(PADH, np.nan)])
    new = np.empty(len(s))
    for (a, b_), r in (((0, i0 + 1), 1), ((i0 + 1, i30), 2), ((i30, len(s)), 3)):
        acc = np.zeros(b_ - a)
        for d, m in rules[r]:
            acc += m * Vp[PADL + a + d: PADL + b_ + d]
        new[a:b_] = acc
    V = new
    if k in want:
        record[k] = V[W - k // 2]        # s0 = -.0005 k = -k/2 thousandths
assert not np.isnan(V).any()
pot = lambda b: 1 + 1000 * 2 ** (-b / 8000) + 10 * 2 ** (-3 * b / 8000)
for b in sorted(record):
    print(f"   b={b}: normalized mass V_b(s0) = {record[b]:.10f}, potential bound F(s0) = {pot(b):.4f}, "
          f"-log2(V_b - 1)/b = {-math.log2(record[b] - 1) / b if record[b] > 1 else float('inf'):.2e}")
print(f"   ({time.time() - t0:.0f} s)")

# ---------------- (B) ----------------
probs = [1 / 64, 17 / 64, 38 / 64, 8 / 64]
q = [1.0, 63 / 64, 46 / 64, 8 / 64]
mu3 = 117 / 64
cth = [0, 137, 1550, 3000]          # thousandths
# vertex rules of {a >= 0 : a0 + sum_{i<=r} a_i >= r, r = 1..3}: interval matrix (TU) -> integral; minimal ones
verts = []
for a in itertools.product(range(4), repeat=4):
    feas = lambda a: all(a[0] + sum(a[1:r + 1]) >= r for r in (1, 2, 3))
    if feas(a) and all(not feas(a[:i] + (a[i] - 1,) + a[i + 1:]) for i in range(4) if a[i] > 0):
        verts.append(a)
print(f"(B) {len(verts)} minimal integral rules: {verts}")
BM = 400
Vt = np.ones(1000 * BM + 1)          # V_0(beta) = 1 for beta >= 0
out = {}
t0 = time.time()
for k in range(1, BM + 1):
    Vp = np.concatenate([np.full(3000, np.inf), Vt])
    best = np.full(len(Vt), np.inf)
    for a in verts:
        acc = np.zeros(len(Vt))
        for i in range(4):
            if a[i]:
                acc = acc + a[i] * q[i] / mu3 * Vp[3000 - cth[i]: 3000 - cth[i] + len(Vt)]
        best = np.minimum(best, acc)
    Vt = best
    out[k] = Vt[1000 * k]
lp = {24: 1.183329, 30: 1.177653, 36: 1.167665, 42: 1.173138, 48: 1.161676}
print("   best tree vs exact LP (d_theorem_big.out):", {b: (round(out[b], 6), lp[b]) for b in lp})
print("   best adaptive tree C_b^tree:", {b: round(out[b], 6) for b in (10, 20, 50, 100, 150, 200, 300, 400)})
print(f"   ({time.time() - t0:.0f} s)")
