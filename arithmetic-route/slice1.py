#!/usr/bin/env python3
"""Project 156, the endpoint question on small cases: the largest ratio ||R||_1 / ||S R||_1
over real functions R of degree <= D on Z_3^l (S = one total slice), by alternating linear
programmes started from random sign patterns (a lower bound for the true maximum; 3 is
perfect balance; "unbounded" means some R of that degree vanishes on S)."""
import itertools, math, random, time
import numpy as np
from scipy.optimize import linprog
rng = np.random.default_rng(1561)
def slice_ratio(l, D, restarts=6, iters=25):
    pts = list(itertools.product(range(3), repeat=l)); n = len(pts)
    freqs = [al for al in itertools.product(range(3), repeat=l) if sum(1 for x in al if x) <= D]
    cols = []; seen = set()
    for al in freqs:                                       # real basis: cos and sin of each frequency pair
        neg = tuple((-x) % 3 for x in al)
        if al in seen: continue
        seen.add(al); seen.add(neg)
        ph = np.array([2 * math.pi * sum(a * b for a, b in zip(al, x)) / 3 for x in pts])
        cols.append(np.cos(ph))
        if neg != al: cols.append(np.sin(ph))
    M = np.stack(cols, axis=1); k = M.shape[1]
    S = np.array([sum(x) % 3 == 0 for x in pts]); MS = M[S]; MB = M[~S]; nS = MS.shape[0]
    # variables: coefficients c (k, free), u (nS, >= 0) with |MS c| <= u, sum u <= 1; maximise sigma . (MB c)
    Aub = np.block([[MS, -np.eye(nS)], [-MS, -np.eye(nS)], [np.zeros((1, k)), np.ones((1, nS))]])
    bub = np.concatenate([np.zeros(2 * nS), [1.0]])
    bounds = [(None, None)] * k + [(0, None)] * nS
    best = 0.0
    for rs in range(restarts):
        sig = rng.choice([-1.0, 1.0], size=MB.shape[0]); cur = 0.0
        for it in range(iters):
            res = linprog(np.concatenate([-(sig @ MB), np.zeros(nS)]), A_ub=Aub, b_ub=bub, bounds=bounds, method="highs")
            if res.status == 3: return math.inf, k          # unbounded: some R of this degree vanishes on S
            if res.status != 0: break
            c = res.x[:k]; val = np.abs(MB @ c).sum()
            if val <= cur + 1e-9: break
            cur = val; sig = np.sign(MB @ c); sig[sig == 0] = 1
        best = max(best, cur)
    return 1 + best, k                                    # ||R||_1 / ||S R||_1 = 1 + ||B R||_1 / ||S R||_1
for l, Ds, rs in ((3, (1, 2), 6), (4, (1, 2), 6), (5, (1, 2, 3), 6), (6, (1, 2, 3), 3), (7, (1, 2, 3), 2)):
    row = []
    for D in Ds:
        val, k = slice_ratio(l, D, restarts=rs, iters=8)
        row.append(f"D = {D}: " + ("unbounded" if val == math.inf else f"{val:.2f}"))
    print(f"  l = {l}: largest ||R||_1 / ||S R||_1 found (3 is perfect balance): " + "; ".join(row), flush=True)
# the vanishing example: two frequencies differing by the all-ones vector
for l, D in ((4, 2), (6, 3), (7, 4)):
    a_ones = l - D
    al = [1] * a_ones + [0] * (l - a_ones); be = [(x - 1) % 3 for x in al]
    sup = (sum(1 for x in al if x), sum(1 for x in be if x))
    mx = 0.0
    for x in itertools.product(range(3), repeat=l):
        if sum(x) % 3 == 0:
            w = np.exp(2j * math.pi / 3)
            mx = max(mx, abs(w ** sum(p * q for p, q in zip(al, x)) - w ** sum(p * q for p, q in zip(be, x))))
    print(f"  l = {l}: frequencies with supports {sup} (both <= D = {D}) differ by the all-ones vector; the difference of the characters vanishes on the slice (max {mx:.1e})")
