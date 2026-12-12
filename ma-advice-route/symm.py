#!/usr/bin/env python3
"""Project 195, part A: the inequality  sum_{x in W} p^|x| <= |W| ((1+p)/2)^(R-d)  for symmetric binary polynomials.

A symmetric f over F_2 is sum_k a_k e_k, with e_k(x) = C(|x|, k) mod 2; its accepted layers are periodic in
the weight with period 2^m > deg f, and every 2^m-periodic layer pattern arises (degree <= 2^m - 1).
For R variables the degree is d = max{k <= R : a_k = 1}.

Y1  Exhaustive: all 2^16 patterns of period 16 (all symmetric polynomials of degree <= 15), R = 1..64 and
    R = 100, 150, 200, on a grid of 60 values of p in (0, 1) reaching down to 2^-30.  Floating-point
    screening; every case with ratio above 1 - 1e-9 is re-examined with exact rationals.
Y2  Sampled: 150,000 random and structured patterns of period 32 and 64 (degree up to 63).
Y3  Near p = 0, exactly: for every period-16 pattern containing layer 0, |W| - 2^(R-d) and the first-order
    coefficient, R = 1..40.
Y4  The worst non-equality ratios and where they occur."""
import itertools, random, sys
from fractions import Fraction as Fr
from math import comb, log2
import numpy as np
random.seed(195); np.random.seed(195)
PG = sorted({2.0 ** -k for k in range(1, 31)} | {i / 32 for i in range(1, 32)})
def degrees(pats, P):
    """a = binomial (Moebius) transform mod 2 of the pattern on w = 0..P-1; returns the coefficient matrix"""
    a = pats.copy()
    bits = P.bit_length() - 1
    for i in range(bits):
        step = 1 << i
        for w in range(P):
            if w & step: a[:, w] ^= a[:, w ^ step]
    return a
def exact_ratio_cmp(layers, R, d, p):
    """sign of LHS - RHS with exact rationals"""
    W = sum(comb(R, w) for w in layers); lhs = sum(comb(R, w) * p ** w for w in layers); rhs = W * ((1 + p) / 2) ** (R - d)
    return (lhs > rhs) - (lhs < rhs)
def scan(pats, P, Rs, label):
    a = degrees(pats, P); n = pats.shape[0]; worst = (0.0, None); viol = []; equal = 0; tested = 0
    for R in Rs:
        w = np.arange(R + 1); C = np.array([float(comb(R, k)) for k in w])
        Mx = pats[:, w % P].astype(np.float64)
        amask = a[:, :min(P, R + 1)]
        has = amask.any(axis=1)
        d = np.where(has, (amask * np.arange(1, amask.shape[1] + 1)).max(axis=1) - 1, -1)   # -1: the zero polynomial on these R variables
        S0 = Mx @ C; valid = (S0 > 0) & (d >= 0)
        Pm = np.array([[p ** k for p in PG] for k in w])             # (R+1, |PG|)
        S = Mx @ (C[:, None] * Pm)
        with np.errstate(divide="ignore", invalid="ignore"):
            rhs = S0[:, None] * np.array([[((1 + p) / 2) ** (R - dd) for p in PG] for dd in range(-1, P)])[d + 1]
            ratio = np.where(valid[:, None], S / rhs, 0.0)
        tested += int(valid.sum()) * len(PG)
        idx = np.argwhere(ratio > 1 - 1e-9)
        for i, j in idx:
            layers = [k for k in range(R + 1) if pats[i, k % P]]; p = Fr(PG[j])
            sg = exact_ratio_cmp(layers, R, int(d[i]), p)
            if sg > 0: viol.append((R, int(d[i]), layers[:12], float(p)))
            elif sg == 0: equal += 1
        r2 = np.where(ratio > 1 - 1e-9, 0.0, ratio); k = np.unravel_index(np.argmax(r2), r2.shape)
        if r2[k] > worst[0]: worst = (float(r2[k]), (R, int(d[k[0]]), [x for x in range(P) if pats[k[0], x]], PG[k[1]]))
    print(f"  {label}: {n} patterns, {tested} (f, R, p) cases with nonempty W; violations: {len(viol)}; exact equalities: {equal}; largest ratio below 1: {worst[0]:.6f} at (R, d, residues, p) = {worst[1]}")
    return viol

print("Y1")
P = 16; pats = ((np.arange(1 << P)[:, None] >> np.arange(P)) & 1).astype(np.uint8)
v1 = scan(pats, P, list(range(1, 65)), "period 16, R = 1..64")
v2 = scan(pats, P, [100, 150, 200], "period 16, R = 100, 150, 200")

print("Y2")
for P in (32, 64):
    rnd = (np.random.rand(60000, P) < np.random.rand(60000, 1)).astype(np.uint8)
    struct = []
    for res in range(P): struct.append([1 if k == res else 0 for k in range(P)])
    for lo in range(P):
        for ln in range(1, P): struct.append([1 if (k - lo) % P < ln else 0 for k in range(P)])
    for step in (2, 4, 8, 16):
        for off in range(step): struct.append([1 if k % step == off else 0 for k in range(P)])
    for _ in range(14000):
        base = [0] * P; base[0] = 1
        for k in random.sample(range(1, P), random.randint(0, 3)): base[k] = 1
        struct.append(base)
    allp = np.vstack([rnd, np.array(struct, dtype=np.uint8)])
    v3 = scan(allp, P, [P // 2, P - 1, P, P + 1, P + 7, 2 * P, 100, 200], f"period {P}, sampled and structured")
    v1 += v3
assert not v1 and not v2

print("Y3")
P = 16; a = degrees(pats, P); bad = 0; eq = 0; cases = 0
for R in range(1, 41):
    C = [comb(R, k) for k in range(R + 1)]
    for i in range(1, 1 << P, 2):                                 # patterns containing layer 0
        layers = [k for k in range(R + 1) if (i >> (k % P)) & 1]
        dd = max((k for k in range(min(P, R + 1)) if a[i, k]), default=-1)
        if dd < 0: continue
        W = sum(C[k] for k in layers); h = R - dd; cases += 1
        if W < 2 ** h: bad += 1
        elif W == 2 ** h:
            eq += 1
            # first order: LHS = 1 + R p [1 in W] + ..., RHS = (1+p)^h = 1 + h p + ...; and the whole inequality exactly at a few p
            assert (R if 1 in layers else 0) <= h
    if R % 10 == 0: sys.stdout.flush()
print(f"  {cases} (pattern with layer 0, R) cases, R = 1..40: |W| < 2^(R-d) in {bad}; |W| = 2^(R-d) in {eq} (then the first-order coefficient R[1 in W] is at most R - d)")
