#!/usr/bin/env python3
"""Side project 242, part B: post 20353366 (scalar domination of R = prod rank M_i, 2x2 uniform blocks). Self-contained.

 B1 the bracket constant 1/16 - (5/8) log2(16/15) > 0: exact ((16/15)^10 < 2) and a rigorous interval; the worst m of
    2^-t (16/15)^(b-m) over m <= floor(3b/8) at finite b (exact).
 B2 the endpoint exponent E = .72 + 1 + (1/2)log2(3/8) - .72 H2(.5/.72) - log2(21/16): exact integer comparisons
    E < -0.019 and E < -0.0191, and a rigorous interval.
 B3 the construction W at finite b (exact rationals): pointwise domination W >= 2^j on every nonzero layer, the
    monotonicity of the high-layer ratio, and the exact cost ratio E W / (21/16)^b.
 B4 brute force at b = 8: every hash matrix H for every subset S, all 3^8 block-type tuples; the H-average of the
    supports equals the closed form used in B3, and the cost formula is exact.
 B5 (float, exploratory) the decay rates of the three error terms at the post's parameters and the best choice."""
import itertools, math
from fractions import Fraction as Fr
from math import comb
import numpy as np

# ---------- rigorous logarithms: ln r = 2 atanh((r-1)/(r+1)), partial sum plus geometric tail bound
def ln_iv(r, N=80):
    r = Fr(r); assert r > 0
    if r < 1: lo, hi = ln_iv(1 / r, N); return (-hi, -lo)
    y = (r - 1) / (r + 1); y2 = y * y; s = Fr(0); p = y
    for n in range(N): s += p / (2 * n + 1); p *= y2
    return (2 * s, 2 * s + 2 * p / ((2 * N + 1) * (1 - y2)))
LN2 = ln_iv(2)
def iv_add(a, b): return (a[0] + b[0], a[1] + b[1])
def iv_scale(c, a): c = Fr(c); return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])
def iv_div_pos(a, d): return (a[0] / d[1] if a[0] >= 0 else a[0] / d[0], a[1] / d[0] if a[1] >= 0 else a[1] / d[1])
def log2_iv(r): return iv_div_pos(ln_iv(r), LN2)
def fmt(iv, nd=7): return f"[{float(iv[0]):.{nd}f}, {float(iv[1]):.{nd}f}]"

print("B1: bracket constant")
assert 2 * 15 ** 10 > 16 ** 10
lam = log2_iv(Fr(16, 15)); const = iv_add((Fr(1, 16), Fr(1, 16)), iv_scale(Fr(-5, 8), lam))
assert const[0] > 0
print(f"  (16/15)^10 < 2 exactly, so log2(16/15) < 1/10 and 1/16 - (5/8)log2(16/15) = (5/8)(1/10 - log2(16/15)) > 0; value in {fmt(const)}")
def worst_bracket(b):
    M = 3 * b // 8; best = None
    for m in range(M + 1):
        t = (b - 2 * m) // 4; v = Fr(16, 15) ** (b - m) / 2 ** t
        if best is None or v > best[0]: best = (v, m)
    return best
first = {}
def worst_log2(b):   # float scan only (informative); printed rows below are exact
    return max((b - m) * math.log2(16 / 15) - (b - 2 * m) // 4 for m in range(3 * b // 8 + 1))
wl = {b: worst_log2(b) for b in range(8, 6001)}
for thr in (0.0, math.log2(0.1), math.log2(0.01)):
    first[thr] = next(b for b in range(8, 6001) if all(wl[bb] < thr for bb in range(b, 6001)))
print("  max over m <= floor(3b/8) of 2^-t (16/15)^(b-m) [extra mean factor of the hashed suffix]:")
for b in (64, 200, 400, 1000, 2000, 4000):
    v, m = worst_bracket(b); print(f"    b = {b}: {float(v):.4g} at m = {m}")
print(f"  (float scan) it stays below 1, 0.1, 0.01 for all b >= {first[0.0]}, {first[math.log2(0.1)]}, {first[math.log2(0.01)]} (scanned to 6000)")

print("B2: endpoint exponent")
# 2^(50E) = 2^139 3^-97 5^50 7^-50 11^11  (b = 50: j = 36, l = 25, 36 H2(25/36) = log2(36^36 / (25^25 11^11)))
num = 2 ** 139 * 5 ** 50 * 11 ** 11; den = 3 ** 97 * 7 ** 50
assert Fr(num, den) == Fr(2 ** 86) * Fr(3, 8) ** 25 * Fr(25 ** 25 * 11 ** 11, 36 ** 36) * Fr(16, 21) ** 50
assert num ** 20 * 2 ** 19 < den ** 20           # 50E < -0.95  <=>  E < -0.019
assert num ** 200 * 2 ** 191 < den ** 200        # 50E < -0.955 <=>  E < -0.0191
assert not (num ** 200 * 2 ** 192 < den ** 200)  # E > -0.0192
l2 = {p: log2_iv(p) for p in (3, 5, 7, 11)}
E50 = (Fr(139), Fr(139))
for p, c in ((3, -97), (5, 50), (7, -50), (11, 11)): E50 = iv_add(E50, iv_scale(c, l2[p]))
E = iv_scale(Fr(1, 50), E50)
print(f"  E = (1/50) log2(2^139 3^-97 5^50 7^-50 11^11) in {fmt(E)}; exact: -0.0192 < E < -0.0191 < -0.019")

print("B3: the construction at finite b (exact)")
def construction(b):
    M = 3 * b // 8; l = b // 2; jl = (18 * b) // 25          # low layers j <= .72b, high layers j > .72b
    low_val = [1]; cjM = 1 if M == 0 else 0                    # low_val[j] = sum_(m <= M) C(j, m); cjM = C(j, M)
    for j in range(b):
        low_val.append(2 * low_val[j] - cjM)
        cjM = comb(j + 1, M) if j + 1 == M else (cjM * (j + 1) // (j + 1 - M) if j + 1 > M else 0)
    assert all(low_val[j] == sum(comb(j, m) for m in range(min(M, j) + 1)) for j in range(0, b + 1, max(1, b // 16)))
    worst = min(Fr(low_val[j], 2 ** j) for j in range(jl + 1)); scale = 1 / worst
    ok = all(scale * low_val[j] >= 2 ** j for j in range(jl + 1)) and l <= jl + 1   # high layers: 2^j C(j,l)/C(j,l) = 2^j
    mono = all(2 * (j + 1 - l) <= j + 1 for j in range(jl + 1, b - 1)) and Fr(2 * (b - l), b) <= 1 + Fr(1, b)
    low_cost = sum(comb(b, m) * Fr(3, 8) ** m * (Fr(15, 16) ** (b - m) + Fr(1, 2 ** ((b - 2 * m) // 4)) * (1 - Fr(15, 16) ** (b - m))) for m in range(M + 1))
    j0 = jl + 1; r_first = Fr(2 ** j0 * comb(b, l), comb(j0, l)) * Fr(3, 8) ** l
    high_bound = (b - jl) * r_first * (1 + Fr(1, b))          # all later r_j <= r_first (last step at most 1 + 1/b)
    tot = Fr(21, 16) ** b
    return ok, mono, float(1 - worst), float(scale * low_cost / tot), float(high_bound / tot), float((scale * low_cost + high_bound) / tot)
for b in (8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192):
    ok, mono, eps, lowr, highr, totr = construction(b)
    assert ok and mono
    print(f"  b = {b:5d}: W >= 2^j on all nonzero layers: {ok}; high ratio nonincreasing (last step <= 1+1/b): {mono}; "
          f"eps = {eps:.3g}; E W/(21/16)^b <= {totr:.4f} (low part exactly {lowr:.4f}, high part <= {highr:.3g})")

print("B4: brute force at b = 8")
b = 8; M = 3 * b // 8
types = np.indices((3,) * b, dtype=np.int8).reshape(b, -1).T
mult = np.ones(len(types), dtype=np.int64)
for i in range(b): mult *= np.array([1, 9, 6], dtype=np.int64)[types[:, i]]
Wlow = [Fr(0)] * len(types); maxdeg = 0
Wacc = np.zeros(len(types), dtype=object)
for m in range(M + 1):
    t = (b - 2 * m) // 4
    for S in itertools.combinations(range(b), m):
        comp = [i for i in range(b) if i not in S]; nh = 1 << (t * len(comp))
        maxdeg = max(maxdeg, 2 * m + 4 * t)
        base = np.ones(len(types), dtype=bool)
        for i in S: base &= types[:, i] == 2
        zz = (types[:, comp] == 0).astype(np.int64)
        cnt = np.zeros(len(types), dtype=np.int64)
        for hm in range(nh):
            ok = base.copy()
            for r_ in range(t):
                row = np.array([(hm >> (r_ * len(comp) + c)) & 1 for c in range(len(comp))], dtype=np.int64)
                ok &= ((zz @ row) & 1) == 0
            cnt += ok
        Wacc += np.array([Fr(int(c), nh) for c in cnt], dtype=object) if cnt.any() else 0
ninv = (types == 2).sum(axis=1); nzero = (types == 0).sum(axis=1)
bad = 0
for idx in range(len(types)):
    j, n0 = int(ninv[idx]), int(nzero[idx])
    closed = sum(comb(j, m) * (1 if n0 == 0 else Fr(1, 2 ** ((b - 2 * m) // 4))) for m in range(min(M, j) + 1))
    if Wacc[idx] != closed: bad += 1
cost_brute = sum(Wacc[idx] * int(mult[idx]) for idx in range(len(types))) / Fr(16 ** b)
cost_formula = sum(comb(b, m) * Fr(3, 8) ** m * (Fr(15, 16) ** (b - m) + Fr(1, 2 ** ((b - 2 * m) // 4)) * (1 - Fr(15, 16) ** (b - m))) for m in range(M + 1))
assert bad == 0 and cost_brute == cost_formula and maxdeg <= b
print(f"  all 3^8 type tuples: H-averaged low part equals sum_(S in J, |S|<=3) (1 if no zero else 2^-t) exactly (mismatches: {bad}); "
      f"exact cost {float(cost_brute):.6f} = closed form; max degree 2m + 4t = {maxdeg} <= 8")

print("B5 (float): decay rates per block (bits)")
L2 = math.log2(16 / 15)
def H2(p): return 0.0 if p <= 0 or p >= 1 else -p * math.log2(p) - (1 - p) * math.log2(1 - p)
def rates(a, x):   # a = M/b, x = high threshold
    r_br = (0.25 - L2) - a * (0.5 - L2)
    r_tail = x * (1 - H2(a / x)) if a > x / 2 else -1
    r_high = -(x + 1 + 0.5 * math.log2(3 / 8) - x * H2(0.5 / x) - math.log2(21 / 16))
    return r_br, r_tail, r_high
rb, rt, rh = rates(3 / 8, 0.72)
print(f"  post's parameters (M = 3b/8, x = .72): bracket {rb:.5f}, low tail (Chernoff-KL) {rt:.5f}, high {rh:.5f}; overall {min(rb, rt, rh):.5f}")
best = max(((min(rates(a, x)), a, x) for a in np.linspace(0.34, 0.386, 461) for x in np.linspace(0.69, 0.77, 801)), key=lambda z: z[0])
print(f"  best (M/b, x) = ({best[1]:.4f}, {best[2]:.4f}): overall rate {best[0]:.5f}")
print("B: all checks passed")
