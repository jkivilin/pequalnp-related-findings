#!/usr/bin/env python3
"""Project 235 (post 20352219): exact checks and small searches (self-contained).

Single copy: 24 bits = four 6-bit blocks, parities p1..p4, M = [[p1, p2], [p3, p4]] over GF(2), E = {M invertible}.
 C1  rank(M)/2 costs 21/32; the nine forms u^T M v (weight 1/6) cover E at cost 3/4; all 32 affine forms over GF(2) in the
     parity span satisfy |S n E| <= |S|/2 (forms outside the span are independent of E).
 C2  The lemma |S n E| <= |S|/2 for affine forms f = c0 + sum c_i x_i on the 24 bits:
       EXHAUSTIVE over GF(3) (every coefficient vector, up to permutations inside blocks: 28^4 block types x 3 constants);
       exhaustive for coefficients in {0, +1, -1} over GF(5), GF(7), GF(11), GF(13) and the integers (every constant);
       random coefficient vectors over GF(5), GF(7), GF(11) and small integers.
 C3  Atoms: the largest atom of Bin(12, 1/2) modulo p (p = 3, 5, 7, 11, 13) and over the integers; the six-bit residue
     counts modulo 3 by parity; the smallest entry of the convolutions of two such laws.
 C4  Two copies, multi-affine forms over GF(2) (degree <= 1 in each copy): |S n E^2| <= |S|/4 (random sample), and the costs.
 C5  Uniform k x k matrices over GF(2), k = 2, 3, 4: gamma_k = P(invertible), E[rank]/k, gamma_k^(1/k), the largest
     P(invertible | <A, M> = c) over affine forms, and the degree-1 GF(2)-scalar optimum gamma_k / (2 rho_k).
 C6  Two copies with TOTAL degree 2 over GF(2) (8 parity bits): annealing over quadrics for the largest |S n E^2| / |S|
     (the determinant of one copy has 3/8), and annealing over k x k matrices with quadratic entries (k = 2, 3, 4) for the
     smallest E[rank] / min_{E^2} rank (the 1 x 1 determinant has 3/8)."""
import itertools, random, math
from fractions import Fraction as Fr
from math import comb
import numpy as np
random.seed(235); np.random.seed(235)
INV = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1) if (a * d + b * c) % 2 == 1]
def rk2(a, b, c, d): return 2 if (a * d + b * c) % 2 else (1 if (a or b or c or d) else 0)
# ---------- C1
mats = list(itertools.product((0, 1), repeat=4)); cost_rank = Fr(sum(rk2(*m) for m in mats), 2 * 16)
nz = [(1, 0), (0, 1), (1, 1)]; forms9 = [(u, v) for u in nz for v in nz]
def uMv(u, m, v): return (u[0] * (m[0] * v[0] + m[1] * v[1]) + u[1] * (m[2] * v[0] + m[3] * v[1])) % 2
hits = {m: sum(uMv(u, m, v) for u, v in forms9) for m in INV}; cost9 = Fr(9, 6) * Fr(1, 2); ok_span = True; worst_span = Fr(0)
for A in itertools.product((0, 1), repeat=4):
    for c in (0, 1):
        S = [m for m in mats if (sum(x * y for x, y in zip(A, m)) + c) % 2 == 1]
        if S: r = Fr(sum(1 for m in S if m in INV), len(S)); ok_span &= r <= Fr(1, 2); worst_span = max(worst_span, r)
print(f"C1: rank(M)/2 costs {cost_rank}; nine forms: every invertible point is hit {set(hits.values())} times, cost {cost9}; GF(2) forms in the parity span: |S n E| <= |S|/2: {ok_span} (largest ratio {worst_span})")
assert cost_rank == Fr(21, 32) and set(hits.values()) == {6} and ok_span
# ---------- C2
types = [(i, j, 6 - i - j) for i in range(7) for j in range(7 - i)]; assert len(types) == 28
Imat = np.zeros((4, 4)); 
for (a, b, c, d) in INV: Imat[2 * a + b, 2 * c + d] = 1
def exhaustive_pm1(p, label):
    D = np.zeros((28, 2, p))
    for t, (i, j, k) in enumerate(types):
        for a in range(i + 1):
            for b in range(j + 1):
                for c in range(k + 1): D[t, (a + b + c) & 1, (a - b) % p] += comb(i, a) * comb(j, b) * comb(k, c)
    F = np.fft.rfft(D, axis=2); FP = np.einsum('saf,tbf->stabf', F, F).reshape(784, 4, -1)       # pairs of blocks, parity pair index 2*pa + pb
    ZE = np.rint(np.fft.irfft(np.einsum('xaf,ab,ybf->xyf', FP, Imat, FP), n=p, axis=2)).astype(np.int64)
    Z = np.rint(np.fft.irfft(np.einsum('xaf,ybf->xyf', FP, FP), n=p, axis=2)).astype(np.int64)
    E_size = 6 * 2 ** 20; lhs = 2 * (E_size - ZE); rhs = 2 ** 24 - Z; viol = int((lhs > rhs).sum()); nonempty = rhs > 0; eq = int(((lhs == rhs) & nonempty).sum())
    print(f"  {label}: {Z.size} (block types, constant) cases: violations {viol}; equality in {eq}; largest zero-set density {Z.max() / 2 ** 24:.4f}"); assert viol == 0
print("C2:")
exhaustive_pm1(3, "GF(3), ALL affine forms")
for p in (5, 7, 11, 13): exhaustive_pm1(p, f"GF({p}), coefficients in {{0, +1, -1}}")
exhaustive_pm1(53, "integers (computed modulo 53 > 48, no wrap-around), coefficients in {0, +1, -1}")
def general_check(coefs, c0, p):
    """coefs: 4 lists of 6 coefficients; p = modulus or None for the integers."""
    dist = {(0, ()): 1}
    for blk in coefs:
        bd = {}
        for pat in range(64):
            v = sum(blk[i] for i in range(6) if (pat >> i) & 1); par = bin(pat).count("1") & 1
            if p: v %= p
            bd[(v, par)] = bd.get((v, par), 0) + 1
        nd = {}
        for (v, pars), cnt in dist.items():
            for (bv, par), bc in bd.items():
                key = ((v + bv) % p if p else v + bv, pars + (par,)); nd[key] = nd.get(key, 0) + cnt * bc
        dist = nd
    tgt = (-c0) % p if p else -c0; Z = sum(c for (v, pars), c in dist.items() if v == tgt); ZE = sum(c for (v, pars), c in dist.items() if v == tgt and pars in INV)
    return 2 * (6 * 2 ** 20 - ZE) <= 2 ** 24 - Z
nr = 0
for p in (5, 7, 11, None):
    for _ in range(1500):
        rng = range(p) if p else range(-3, 4); style = random.random()
        coefs = [[random.choice(rng) if random.random() < (0.9 if style < 0.5 else 0.6) else 0 for _ in range(6)] for _ in range(4)]
        if style > 0.8:
            c = random.choice([x for x in rng if x]); d = random.choice([x for x in rng if x]); coefs = [[random.choice((c, -c, d, 0)) for _ in range(6)] for _ in range(4)]
        assert general_check(coefs, random.choice(rng), p); nr += 1
print(f"  random coefficient vectors over GF(5), GF(7), GF(11) and integers in [-3, 3]: {nr} cases, no violation")
# ---------- C3
print("C3:", "; ".join(f"mod {p}: max atom {max(sum(comb(12, k) for k in range(12 + 1) if k % p == r) for r in range(p))}/4096" for p in (3, 5, 7, 11, 13)), f"; integers: {comb(12, 6)}/4096")
ev = [sum(comb(6, k) for k in range(0, 7, 2) if k % 3 == r) for r in range(3)]; od = [sum(comb(6, k) for k in range(1, 7, 2) if k % 3 == r) for r in range(3)]
conv = lambda x, y: [sum(x[i] * y[(r - i) % 3] for i in range(3)) for r in range(3)]
print(f"    six-bit residue counts mod 3: even parity {ev}, odd parity {od}; convolutions {conv(ev, ev)}, {conv(ev, od)}, {conv(od, od)}: smallest entry {min(conv(ev, ev) + conv(ev, od) + conv(od, od))}/1024")
assert max(sum(comb(12, k) for k in range(13) if k % 5 == r) for r in range(5)) == 948 and min(conv(ev, ev) + conv(ev, od) + conv(od, od)) == 220
# ---------- C4
pts = list(range(256)); E2 = sum(1 << x for x in pts if tuple((x >> i) & 1 for i in range(4)) in INV and tuple((x >> (4 + i)) & 1 for i in range(4)) in INV)
def tt(mask): return sum(1 << x for x in pts if x & mask == mask)
okc4 = True; worst4 = Fr(0)
for _ in range(20000):
    S = 0
    for m1 in range(16):
        for m2 in range(16):
            if bin(m1).count("1") <= 1 and bin(m2).count("1") <= 1 and random.random() < 0.5: S ^= tt(m1 | (m2 << 4))
    if S: r = Fr(bin(S & E2).count("1"), bin(S).count("1")); okc4 &= r <= Fr(1, 4); worst4 = max(worst4, r)
print(f"C4: 20000 random multi-affine forms on two copies (GF(2)): |S n E^2| <= |S|/4: {okc4} (largest ratio {worst4}); costs: scalar (3/4)^b, matrix (21/32)^b, ratio (8/7)^b; total degree b: (3/8)^(b/2) = {math.sqrt(3 / 8):.5f}^b < {21 / 32:.5f}^b"); assert okc4
# ---------- C5
def rank_rows(rows):
    rows = list(rows); r = 0
    while rows:
        pv = rows.pop()
        if pv == 0: continue
        r += 1; hb = pv.bit_length() - 1; rows = [x ^ pv if (x >> hb) & 1 else x for x in rows]
    return r
print("C5:")
for k in (2, 3, 4):
    allm = range(1 << (k * k)); rk = [rank_rows([(m >> (k * i)) & ((1 << k) - 1) for i in range(k)]) for m in allm]; gam = Fr(sum(1 for r in rk if r == k), len(rk)); er = Fr(sum(rk), len(rk) * k); rho = Fr(0)
    for r in range(1, k + 1):
        A = sum(1 << (k * i + i) for i in range(r))          # diag(1,..,1,0,..): representative of rank r
        for c in (0, 1):
            S = [m for m in allm if (bin(m & A).count("1") + c) & 1]; rho = max(rho, Fr(sum(1 for m in S if rk[m] == k), len(S)))
    print(f"  k = {k}: gamma = {float(gam):.4f}; matrix cost E[rank]/k = {float(er):.4f}; determinant per unit degree gamma^(1/k) = {float(gam) ** (1 / k):.4f}; largest P(inv | form) = {float(rho):.4f}; degree-1 GF(2)-scalar optimum gamma/rho = {float(gam / rho):.4f}; ratio scalar/matrix = {float(gam / rho / er):.4f}")
q = 4; g4 = (1 - 1 / q) * (1 - 1 / q ** 2); p0 = 1 / q ** 4; print(f"  GF(4), k = 2 (formula): gamma = {g4:.4f}, E[rank]/2 = {(2 * g4 + (1 - g4 - p0)) / 2:.4f}, gamma^(1/2) = {math.sqrt(g4):.4f}")
# ---------- C6
monos = [m for m in range(256) if bin(m).count("1") <= 2]; TT = [tt(m) for m in monos]; ALL = (1 << 256) - 1
def ratio(S): n_ = bin(S).count("1"); return (bin(S & E2).count("1") / n_) if n_ else 0.0
best_q = 0.0
for run in range(60):
    S = 0
    for t in TT:
        if random.random() < 0.3: S ^= t
    cur = ratio(S); temp = 0.05
    for step in range(2500):
        t = random.choice(TT); S2 = S ^ t; r2 = ratio(S2)
        if r2 >= cur or random.random() < math.exp((r2 - cur) / temp): S, cur = S2, r2
        temp = max(0.002, temp * 0.998); best_q = max(best_q, cur)
detS = tt(0b1001) ^ tt(0b0110)
print(f"C6: quadrics on two copies over GF(2): largest |S n E^2|/|S| found by annealing (60 runs) = {best_q:.5f}; det of one copy = {ratio(detS):.5f}  => GF(2) scalar optimum at total degree 2 is P(E^2)/rho = {(9 / 64) / max(best_q, ratio(detS)):.5f} if the search is exhaustive enough")
E2pts = [x for x in pts if (E2 >> x) & 1]
def mcost(ent, k):
    tot = 0; mn = 99
    for x in pts:
        r = rank_rows([sum(((ent[i * k + j] >> x) & 1) << j for j in range(k)) for i in range(k)]); tot += r
        if (E2 >> x) & 1: mn = min(mn, r)
    return (tot / 256 / mn) if mn > 0 else 9.9
best_m = {}
for k in (2, 3, 4):
    bestk = 9.9
    for run in range(4 if k < 4 else 3):
        if k == 4 and run == 0:   # start from M1 (x) M2
            ent = [tt((1 << (2 * (i // 2) + (j // 2))) | (1 << (4 + 2 * (i % 2) + (j % 2)))) for i in range(4) for j in range(4)]
        else:
            ent = [0] * (k * k)
            for e in range(k * k):
                for t in TT:
                    if random.random() < 0.15: ent[e] ^= t
        cur = mcost(ent, k); temp = 0.05
        for step in range(1200 if k < 4 else 700):
            e = random.randrange(k * k); t = random.choice(TT); ent[e] ^= t; c2 = mcost(ent, k)
            if c2 <= cur or random.random() < math.exp((cur - c2) / temp): cur = c2
            else: ent[e] ^= t
            temp = max(0.002, temp * 0.997); bestk = min(bestk, cur)
    best_m[k] = bestk
print(f"    matrices with quadratic entries: smallest E[rank]/min rank on E^2 found: " + ", ".join(f"{k}x{k}: {v:.5f}" for k, v in best_m.items()) + f"; the 1x1 determinant: 0.37500; M1 (x) M2: {(21 / 32) ** 2:.5f}; the trivial lower bound P(E^2) = {9 / 64:.5f}")
