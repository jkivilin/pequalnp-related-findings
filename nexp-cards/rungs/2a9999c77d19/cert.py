#!/usr/bin/env python3
"""Project 270 rung 17, card 2a9999c77d19, a = b = 1 (needs numpy and scipy for the LP; the certificate itself is
checked with exact rationals; python3 -I cert.py).
(1) For T_7 (6 messages + universal passer, block i rejecting all messages j <= i) it finds a law on passing cells,
    rounds it to rationals, and verifies by exhaustive enumeration with Fractions that EVERY labelling with one label
    per message and per tape certifies mass < 1/2.  So the card's hypothesis fails on T_7.
(2) For T_6 it verifies, again exactly, a mixed family of labellings certifying every passing cell with probability
    >= 1/2 (so 5 messages are possible).
(3) The extraction bound: the least m for which the halving argument yields the T_7 pattern in any history."""
import itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
def labellings(p):
    opts = [list(range(i, p)) + [0] for i in range(1, p)]
    return itertools.product(*opts)
def best_exact(p, mu):
    best = Fr(0)
    for c in labellings(p):
        tot = Fr(0)
        for j in range(2, p + 1):
            bv = Fr(0)
            for th in range(1, j):
                s = sum((mu[(j, i)] for i in range(1, th + 1) if i < j and c[i - 1] == th), Fr(0))
                if s > bv: bv = s
            tot += bv
        if tot > best: best = tot
    return best
def lp_law(p):
    cells = [(j, i) for j in range(2, p + 1) for i in range(1, j)]; idx = {c: k for k, c in enumerate(cells)}; n = len(cells)
    rows = set()
    for c in labellings(p):
        # all row choices would be too many to list; use best responses iteratively instead
        pass
    strategies = []; mu = np.ones(n) / n
    def br(mu):
        best = (-1, None)
        for c in labellings(p):
            tot = 0.0; cov = []
            for j in range(2, p + 1):
                bv = 0.0; bc = []
                for th in range(1, j):
                    cs = [idx[(j, i)] for i in range(1, th + 1) if i < j and c[i - 1] == th]
                    s = sum(mu[k] for k in cs)
                    if s > bv: bv = s; bc = cs
                tot += bv; cov += bc
            if tot > best[0] + 1e-12: best = (tot, frozenset(cov))
        return best
    for _ in range(500):
        v, cov = br(mu)
        if cov in strategies: break
        strategies.append(cov)
        A = np.zeros((len(strategies), n + 1))
        for r, s in enumerate(strategies):
            for k in s: A[r, k] = 1.0
            A[r, n] = -1.0
        res = linprog(c=[0.0] * n + [1.0], A_ub=A, b_ub=np.zeros(len(strategies)), A_eq=[[1.0] * n + [0.0]], b_eq=[1.0],
                      bounds=[(0, None)] * n + [(None, None)], method="highs")
        mu = res.x[:n]
    return cells, mu, strategies
# (1)
p = 7
cells, mu, _ = lp_law(p)
muq = {c: Fr(float(mu[k])).limit_denominator(420) for k, c in enumerate(cells)}
tot = sum(muq.values()); muq = {c: v / tot for c, v in muq.items()}
b = best_exact(p, muq)
print(f"(1) T_7: rational law with common denominator {np.lcm.reduce([v.denominator for v in muq.values()])}; "
      f"best certified mass over all labellings = {b} = {float(b):.6f}; below 1/2: {b < Fr(1, 2)}")
print("    law:", {c: str(v) for c, v in muq.items() if v})
# (2) T_6: solve the dual (mixture of labellings) and verify exactly
p = 6
cells, mu, strategies = lp_law(p)
n = len(cells)
A = np.zeros((n, len(strategies) + 1))
for r, s in enumerate(strategies):
    for k in s: A[k, r] = -1.0
A[:, len(strategies)] = 1.0                       # t - sum_r x_r [cell in s_r] <= 0
res = linprog(c=[0.0] * len(strategies) + [-1.0], A_ub=A, b_ub=np.zeros(n), A_eq=[[1.0] * len(strategies) + [0.0]], b_eq=[1.0],
              bounds=[(0, None)] * len(strategies) + [(None, None)], method="highs")
x = [Fr(float(v)).limit_denominator(1000) for v in res.x[:len(strategies)]]; sx = sum(x); x = [v / sx for v in x]
cover = [sum((x[r] for r, s in enumerate(strategies) if k in s), Fr(0)) for k in range(n)]
print(f"(2) T_6: mixture of {sum(1 for v in x if v)} labellings; least coverage probability of a passing cell = {min(cover)}; at least 1/2: {min(cover) >= Fr(1, 2)}")
# (3)
need = 1
for _ in range(5): need = 2 * need + 1
m = 1
while (m + 1) // 2 < need: m += 1
print(f"(3) chain of 6 messages needs a first set of {need} rejected messages; guaranteed once ceil(m/2) >= {need}, i.e. m >= {m}")
