#!/usr/bin/env python3
"""Side project 242, item (8) follow-up (mine): uniform symmetric 2x2 blocks [[a,b],[b,d]] (3 bits each), where the
post's two inequalities have no common x.  Self-contained.
 E1 one block, degree 1 (float LP, scipy): cheapest nonnegative combination of affine supports that dominates
    (i) the invertibility indicator, (ii) the rank; against Pr[invertible] = 1/2 and mu = 11/8.
 E2 the conditional density max_S Pr[all blocks invertible | S] over all supports S of degree <= b:
    b = 1 (affine on 3 bits) and b = 2 (all 2^22 quadrics on 6 bits), exact; against (3/4)^b and mu^-b."""
from fractions import Fraction as Fr
import itertools
import numpy as np
from scipy.optimize import linprog

pts = [(a, b, d) for a in (0, 1) for b in (0, 1) for d in (0, 1)]
rank = [0 if (a, b, d) == (0, 0, 0) else (2 if (a * d + b) % 2 else 1) for (a, b, d) in pts]
mu = Fr(sum(rank), 8); assert mu == Fr(11, 8)
supps = []
for c in itertools.product((0, 1), repeat=4):
    s = [(c[0] * a + c[1] * b + c[2] * d + c[3]) % 2 for (a, b, d) in pts]
    if any(s) and s not in supps: supps.append(s)
A = np.array(supps, dtype=float).T            # 8 points x supports
cost = A.sum(axis=0) / 8
for name, target in (("invertibility indicator", [1.0 if r == 2 else 0.0 for r in rank]), ("rank", [float(r) for r in rank])):
    res = linprog(cost, A_ub=-A, b_ub=-np.array(target), bounds=(0, None), method="highs")
    ref = 0.5 if name.startswith("inv") else float(mu)
    print(f"E1: dominate the {name} of one symmetric 2x2 block by affine supports: LP optimum {res.fun:.6f} (its mean is {ref})")

def tt(f):   # truth table over 3b bits as python int mask
    return f
for b in (1, 2):
    n = 3 * b; N = 1 << n
    inv = np.ones(N, dtype=bool)
    for blk in range(b):
        x = np.arange(N); a = (x >> (3 * blk)) & 1; bb = (x >> (3 * blk + 1)) & 1; d = (x >> (3 * blk + 2)) & 1
        inv &= ((a * d + bb) & 1) == 1
    Emask = sum(1 << i for i in range(N) if inv[i])
    monos = [m for m in range(N) if bin(m).count("1") <= b]       # monomials of degree <= b
    mono_tt = []
    for m in monos:
        mask = 0
        for i in range(N):
            if (i & m) == m: mask |= 1 << i
        mono_tt.append(mask)
    T = np.zeros(1, dtype=np.uint64)
    for mt in mono_tt: T = np.concatenate([T, T ^ np.uint64(mt)])
    T = T[1:]
    sz = np.bitwise_count(T).astype(np.int64); hit = np.bitwise_count(T & np.uint64(Emask)).astype(np.int64)
    ratio = hit / sz; i = int(np.argmax(ratio))
    best = Fr(int(hit[i]), int(sz[i]))
    print(f"E2: b = {b}: {len(T)} nonzero polynomials of degree <= {b} on {n} bits; max Pr[E | S] = {best} = {float(best):.4f} "
          f"(support size {int(sz[i])}); (3/4)^b = {0.75 ** b:.4f}; mu^-b = {float(1 / mu ** b):.4f}")
print("E: done")
