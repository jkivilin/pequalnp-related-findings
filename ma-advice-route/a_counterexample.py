#!/usr/bin/env python3
"""Side project 242, part A: post 20353358 (counterexample to the total-degree T question). Self-contained.

Model: b = 7k blocks of 4 raw bits (2x2 binary matrices). T = all blocks nonzero, exactly 4k invertible.
f_H = prod_{i<2k} det_i * prod_{j<t} (1 + (H z)_j), z_i = [block 2k+i is zero], t = floor(3k/4).
 A1 degree: ANF of P_H(z) = prod_j (1 + (Hz)_j) for random H (k = 1..4), plus a raw-bit ANF check of the substitution
    degree rule deg = 2*(#det blocks) + 4*deg_z P on a 16-bit instance.
 A2 exact support and T-hits by per-block type counting (zero / rank one / invertible, multiplicities 1, 9, 6):
    k = 1 (b = 7): brute force over 3^7 type tuples AND a direct 2^28 raw-bit evaluation;
    k = 2 (b = 14): all 1024 H, support by enumeration of z, T-hits by brute force over 3^14 type tuples for sample H.
 A3 exact inequalities 5 log2(16/15) < 3/4, Pr[T] = A_b P[Bin(7k,4/7)=4k], GL2 x GL2 transitivity on rank classes,
    and the exact cost / A_b table (mean over H, and best/random H for small k) against sqrt(7/10)."""
import itertools, math, random
from fractions import Fraction as Fr
from math import comb
import numpy as np

random.seed(242)
RK = []
for mv in range(16):
    a, b_, c, d = mv & 1, (mv >> 1) & 1, (mv >> 2) & 1, (mv >> 3) & 1   # matrix [[a, b], [c, d]]
    RK.append(2 if (a * d + b_ * c) & 1 else (1 if mv else 0))
MULT = {0: 1, 1: 9, 2: 6}  # number of 2x2 binary matrices of rank 0, 1, 2
assert [RK.count(r) for r in (0, 1, 2)] == [1, 9, 6]

def anf(tt_bits, n):
    """Moebius transform of a truth table (numpy uint8 array of length 2^n); returns ANF coefficient array."""
    a = tt_bits.copy()
    for i in range(n):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1, :] ^= a[:, 0, :]
        a = a.reshape(-1)
    return a

def anf_degree(tt_bits, n):
    a = anf(tt_bits, n)
    idx = np.nonzero(a)[0]
    if len(idx) == 0: return -1
    pc = np.zeros(len(idx), dtype=np.int64); v = idx.astype(np.int64)
    while v.any(): pc += v & 1; v >>= 1
    return int(pc.max())

def rand_H(t, n): return [[random.randint(0, 1) for _ in range(n)] for _ in range(t)]

def P_truth(H, n):
    """truth table of P_H(z) = prod_j (1 + (Hz)_j) over z in GF(2)^n (bit i of the index = z_i)."""
    z = np.arange(1 << n, dtype=np.int64); out = np.ones(1 << n, dtype=np.uint8)
    for row in H:
        mask = sum(1 << i for i, h in enumerate(row) if h)
        par = np.zeros(1 << n, dtype=np.int64); v = z & mask
        while v.any(): par ^= v & 1; v >>= 1
        out &= (1 - par).astype(np.uint8)
    return out

print("A1: degree")
for k in (1, 2, 3, 4):
    t = (3 * k) // 4; n = 5 * k
    for trial in range(3):
        H = rand_H(t, n); dP = anf_degree(P_truth(H, n), n) if n <= 20 else None
        tot = 4 * k + 4 * dP
        assert dP <= t and tot <= 7 * k
    print(f"  k = {k}: t = {t}; deg_z P_H <= t for 3 random H (last: {dP}); total degree 4k + 4 deg_z P = {tot} <= 7k = {7 * k}")
# raw-bit check of the substitution rule on 16 bits: 1 det block + 3 zero-indicator blocks, t = 2 tests
H = [[1, 1, 0], [0, 1, 1]]
x = np.arange(1 << 16, dtype=np.int64)
blk = [(x >> (4 * i)) & 15 for i in range(4)]
rk = np.array(RK, dtype=np.int64)
det0 = (rk[blk[0]] == 2).astype(np.uint8); zz = [(blk[i + 1] == 0).astype(np.int64) for i in range(3)]
f = det0.copy()
for row in H: f &= (1 - (sum(h * zz[i] for i, h in enumerate(row)) & 1)).astype(np.uint8)
dP = anf_degree(P_truth(H, 3), 3); dfull = anf_degree(f, 16)
print(f"  raw-bit substitution check (16 bits, det block + 3 zero blocks, H = {H}): ANF degree {dfull} = 2 + 4*deg_z P = {2 + 4 * dP}")
assert dfull == 2 + 4 * dP

print("A2: exact support and T-hits")
def support_suffix(H, n):
    """sum over z with Hz = 0 of 15^(n - |z|): number of suffix assignments (16^n raw) that survive the tests."""
    tt = P_truth(H, n).astype(bool); z = np.arange(1 << n, dtype=np.int64)
    w = np.zeros(1 << n, dtype=np.int64); v = z.copy()
    while v.any(): w += v & 1; v >>= 1
    tot = 0
    for wt in range(n + 1): tot += int(np.count_nonzero(tt & (w == wt))) * 15 ** (n - wt)
    return tot

def brute_types(k, H):
    """|S| and |S n T| by enumerating all 3^b type tuples with multiplicities (1, 9, 6) and evaluating f_H on each."""
    b = 7 * k; t = len(H)
    types = np.array(list(itertools.product((0, 1, 2), repeat=b)), dtype=np.int8) if b <= 7 else None
    if types is None:   # b = 14: build the 3^14 grid by broadcasting
        grids = np.indices((3,) * b, dtype=np.int8).reshape(b, -1).T
        types = grids
    mult = np.ones(len(types), dtype=np.int64)
    for i in range(b): mult *= np.array([1, 9, 6], dtype=np.int64)[types[:, i]]
    val = np.ones(len(types), dtype=bool)
    for i in range(2 * k): val &= types[:, i] == 2
    zz = (types[:, 2 * k:] == 0).astype(np.int64)
    for row in H:
        par = (zz @ np.array(row, dtype=np.int64)) & 1; val &= par == 0
    inT = np.all(types != 0, axis=1) & ((types == 2).sum(axis=1) == 4 * k)
    return int(mult[val].sum()), int(mult[val & inT].sum())

def formula_hits(k): return 6 ** (2 * k) * comb(5 * k, 2 * k) * 6 ** (2 * k) * 9 ** (3 * k)

# k = 1: t = 0, f = det_1 det_2
k = 1; H = []
S1, ST1 = brute_types(1, H)
assert S1 == 6 ** 2 * 16 ** 5 and ST1 == formula_hits(1)
# direct raw-bit enumeration of all 2^28 inputs
S_raw = 0; ST_raw = 0; CH = 1 << 24
for c0 in range(0, 1 << 28, CH):
    xx = np.arange(c0, c0 + CH, dtype=np.int64)
    r = [rk[(xx >> (4 * i)) & 15] for i in range(7)]
    fv = (r[0] == 2) & (r[1] == 2)
    inT = np.ones(CH, dtype=bool); ninv = np.zeros(CH, dtype=np.int64)
    for i in range(7): inT &= r[i] != 0; ninv += r[i] == 2
    inT &= ninv == 4
    S_raw += int(np.count_nonzero(fv)); ST_raw += int(np.count_nonzero(fv & inT))
assert (S_raw, ST_raw) == (S1, ST1)
print(f"  k = 1 (b = 7, t = 0): |S| = {S1} = 6^2 16^5; |S n T| = {ST1} = 6^2 15^5 P[Bin(5,2/5)=2] (type count = raw 2^28 count); fraction {ST1 / S1:.4f}")
# k = 2: t = 1, all 1024 H
k = 2; n = 10
sizes = {}
for hm in range(1 << n):
    H = [[(hm >> i) & 1 for i in range(n)]]
    sizes[hm] = 6 ** 4 * support_suffix(H, n)
mean = Fr(sum(sizes.values()), 1 << n)
assert mean == 6 ** 4 * (15 ** n + Fr(16 ** n - 15 ** n, 2))
hmin = min(sizes, key=sizes.get)
for hm in (hmin, 0, (1 << n) - 1, random.randrange(1 << n)):
    H = [[(hm >> i) & 1 for i in range(n)]]
    S2, ST2 = brute_types(2, H)
    assert S2 == sizes[hm] and ST2 == formula_hits(2)
print(f"  k = 2 (b = 14, t = 1): all 1024 H: mean |S| = 6^4 (15^10 + (16^10 - 15^10)/2) exactly; min |S| = {sizes[hmin]} (H of weight {bin(hmin).count('1')}), max = {max(sizes.values())}; "
      f"|S n T| = {formula_hits(2)} for every H (3^14 type brute force on 4 H agrees); best fraction {formula_hits(2) / sizes[hmin]:.4f}")

print("A3: exact inequalities and cost")
assert 16 ** 20 < 8 * 15 ** 20          # 5 log2(16/15) < 3/4
print(f"  5 log2(16/15) < 3/4 exactly (16^20 < 8*15^20); value {5 * math.log2(16 / 15):.5f}")
for k in range(1, 9):
    b = 7 * k; dens = Fr(comb(b, 4 * k) * 6 ** (4 * k) * 9 ** (3 * k), 16 ** b); A = Fr(21, 16) ** b / 2 ** (4 * k)
    assert dens == A * Fr(comb(b, 4 * k) * 4 ** (4 * k) * 3 ** (3 * k), 7 ** b)
print("  Pr[T] = A_b P[Bin(7k,4/7) = 4k] exactly for k = 1..8")
# transitivity of GL2 x GL2 on each rank class
def mul(A, B):
    a = [[A >> 0 & 1, A >> 1 & 1], [A >> 2 & 1, A >> 3 & 1]]; bb = [[B >> 0 & 1, B >> 1 & 1], [B >> 2 & 1, B >> 3 & 1]]
    c = [[(a[i][0] * bb[0][j] + a[i][1] * bb[1][j]) & 1 for j in range(2)] for i in range(2)]
    return c[0][0] | c[0][1] << 1 | c[1][0] << 2 | c[1][1] << 3
GL = [g for g in range(16) if RK[g] == 2]
orb = {r: {mul(mul(g, M), h) for g in GL for h in GL for M in [next(x for x in range(16) if RK[x] == r)]} for r in (0, 1, 2)}
assert all(len(orb[r]) == MULT[r] for r in (0, 1, 2))
print("  GL2 x GL2 orbits on 2x2 binary matrices are exactly the rank classes (sizes 1, 9, 6): with block permutations, transitive on T")
def binp(n, kk, p): return comb(n, kk) * p ** kk * (1 - p) ** (n - kk)
s710 = math.sqrt(0.7); rows = []; first_below = None; first_1pct = None
def lbinp(n, kk, p): return math.lgamma(n + 1) - math.lgamma(kk + 1) - math.lgamma(n - kk + 1) + kk * math.log(p) + (n - kk) * math.log(1 - p)
for k in range(1, 801):   # float scan (logs) for the thresholds; exact rationals for the printed rows
    t = (3 * k) // 4
    brf = 1 + 2.0 ** -t * (math.exp(5 * k * math.log(16 / 15)) - 1)
    costf = math.exp(lbinp(7 * k, 4 * k, 4 / 7) - lbinp(5 * k, 2 * k, 2 / 5)) * brf
    if first_below is None and costf < 1: first_below = k
    if first_1pct is None and costf < 1.01 * s710: first_1pct = k
    if k in (1, 2, 3, 4, 8, 16, 32, 64, 100, 200, 400, 800):
        bracket = 1 + Fr(1, 2 ** t) * (Fr(16, 15) ** (5 * k) - 1)
        pT = binp(7 * k, 4 * k, Fr(4, 7)); pS = binp(5 * k, 2 * k, Fr(2, 5)); cost = pT / pS * bracket
        assert abs(float(cost) / costf - 1) < 1e-9
        rows.append((k, float(bracket), float(pS / bracket), float(cost)))
print(f"  cost/A_b with the H-mean support (an upper bound for the best H); sqrt(7/10) = {s710:.5f}")
for k, br, fr, co in rows: print(f"    k = {k:4d} (b = {7 * k:5d}): bracket {br:.4g}, fraction |S n T|/|S| >= {fr:.4g}, cost/A_b <= {co:.5f}")
print(f"  first k with cost/A_b < 1 (mean bound): k = {first_below} (b = {7 * first_below}); within 1% of sqrt(7/10): k = {first_1pct}")
# best H for small k (exact supports): k = 2 exhaustive above, k = 3, 4 random sample via the character sum
for k, ns in ((2, None), (3, 3000), (4, 1000)):
    t = (3 * k) // 4; n = 5 * k
    if ns is None: best = min(sizes.values()) // 6 ** 4
    else:
        best = None
        for _ in range(ns):
            H = rand_H(t, n); tot = 0
            for y in range(1 << t):   # sum_z [Hz=0] 15^(n-|z|) = 2^-t sum_y prod_i (15 + (-1)^{(H^T y)_i})
                col = [sum(H[r][i] for r in range(t) if y >> r & 1) & 1 for i in range(n)]
                w = sum(col); tot += 16 ** (n - w) * 14 ** w
            tot //= 2 ** t
            best = tot if best is None or tot < best else best
    pT = binp(7 * k, 4 * k, Fr(4, 7)); pS = binp(5 * k, 2 * k, Fr(2, 5))
    print(f"  k = {k}: best H {'(all)' if ns is None else f'(of {ns} random)'}: |S|/(6^2k 15^5k) = {best / 15 ** n:.4f}, cost/A_b = {float(pT / pS * Fr(best, 15 ** n)):.4f}")
print("A: all checks passed")
