#!/usr/bin/env python3
"""Project 270 rung 17, card 2a9999c77d19, case a = b = 1 (self-contained; needs numpy and scipy; python3 -I game.py).
Matrix T_p: positions 1..p, row j passes column i iff i < j (the last row plays the universal passer; this is the
history in which block i rejects every message j <= i on all its tapes).  With one label per message and per tape,
a labelling is a family of all-pass rectangles with disjoint row sets and disjoint column sets; for T_p this is:
every column i picks a cut c(i) in [i, p-1] or nothing, every row j a cut r(j) in [1, j-1] or nothing, and the cell
(j, i) is certified iff c(i) = r(j).
The card's hypothesis for T_p (every law on passing cells has a labelling missing mass <= 1/2) holds iff the value
v(p) = min over laws of the best certified mass is >= 1/2.  v(p) is computed exactly as a linear programme with
constraint generation (best response by enumeration of column choices)."""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
def best_response(p, cells, mu):
    """max over labellings of certified mass; returns (value, set of certified cell indices)."""
    idx = {c: k for k, c in enumerate(cells)}
    best = (-1.0, None)
    opts = [list(range(i, p)) + [0] for i in range(1, p)]          # column i: cut in [i, p-1] or 0 = none
    for c in itertools.product(*opts):
        tot = 0.0; cov = []
        for j in range(2, p + 1):
            # best cut for row j among cuts < j
            bv = 0.0; bc = None
            for th in range(1, j):
                s = 0.0; cs = []
                for i in range(1, min(th, j - 1) + 1):
                    if c[i - 1] == th: s += mu[idx[(j, i)]]; cs.append(idx[(j, i)])
                if s > bv: bv = s; bc = cs
            if bc: tot += bv; cov.extend(bc)
        if tot > best[0] + 1e-12: best = (tot, frozenset(cov))
    return best
def value(p):
    cells = [(j, i) for j in range(2, p + 1) for i in range(1, j)]
    n = len(cells); strategies = []
    mu = np.ones(n) / n
    for it in range(400):
        val, cov = best_response(p, cells, mu)
        if cov not in strategies: strategies.append(cov)
        # LP: minimise t subject to sum_{cells in cov} mu <= t for all strategies, mu a law
        A = np.zeros((len(strategies), n + 1)); 
        for r, s in enumerate(strategies):
            for k in s: A[r, k] = 1.0
            A[r, n] = -1.0
        res = linprog(c=[0.0] * n + [1.0], A_ub=A, b_ub=np.zeros(len(strategies)),
                      A_eq=[[1.0] * n + [0.0]], b_eq=[1.0], bounds=[(0, None)] * n + [(None, None)], method="highs")
        mu = res.x[:n]; t = res.x[n]
        val2, cov2 = best_response(p, cells, mu)
        if val2 <= t + 1e-9: return t, mu, cells, len(strategies)
    return t, mu, cells, len(strategies)
if __name__ == "__main__":
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for p in range(2, pmax + 1):
        t, mu, cells, ns = value(p)
        sup = [(cells[k], round(float(mu[k]), 4)) for k in range(len(cells)) if mu[k] > 1e-6]
        print(f"p = {p} ({p-1} messages + universal passer): value {t:.6f}  ({ns} strategies generated); worst law: {sup[:12]}{' ...' if len(sup) > 12 else ''}", flush=True)
