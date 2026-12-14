#!/usr/bin/env python3
"""Project 270 rung 26, card ef557a012a66 (needs numpy and scipy; python3 -I check.py).
Column j < m has a success demand p_j and fixes a label in [K] before one random Boolean vector is drawn per label;
it succeeds if its label's vector is within e_j of t_j = ([j <= i])_{i<m}.
Claim: all demands can be met iff the columns split into K groups such that in each group every pairwise disjoint
subfamily of the intervals [j-e_j, j+e_j] (clipped to [0,m]) has total demand <= 1.
Brute force: all K^m labelings; per label an LP over laws on ALL Boolean vectors.
Also: for e = 0 and 3K demands strictly between 1/4 and 1/2 with total K, the criterion is the same as a partition
into triples of sum exactly 1 (checked on random instances with exact rationals)."""
import itertools, random
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
def group_slack_lp(m, cols, p, serve, nv):
    if not cols: return 1.0
    A = [[-1.0 if serve[v][j] else 0.0 for v in range(nv)] + [1.0] for j in cols]
    res = linprog(c=[0.0] * nv + [-1.0], A_ub=A, b_ub=[-p[j] for j in cols], A_eq=[[1.0] * nv + [0.0]], b_eq=[1.0],
                  bounds=[(0, None)] * nv + [(None, None)], method="highs")
    return res.x[-1]
def group_ok_criterion(m, cols, e, p):
    I = {j: (max(0, j - e[j]), min(m, j + e[j])) for j in cols}
    for r in range(1, len(cols) + 1):
        for js in itertools.combinations(cols, r):
            if all(I[a][1] < I[b][0] or I[b][1] < I[a][0] for a, b in itertools.combinations(js, 2)):
                if sum(p[j] for j in js) > 1 + 1e-9: return False
    return True
rng = random.Random(12); bad = 0; cnt = 0
for trial in range(200):
    m = rng.choice((2, 3, 4)); K = rng.choice((1, 2)); e = [rng.randint(0, 2) for _ in range(m)]
    p = [rng.choice((0.25, 0.5, 0.75, 1.0)) for _ in range(m)]
    vecs = list(itertools.product((0, 1), repeat=m))
    tgt = [tuple(1 if j <= i else 0 for i in range(m)) for j in range(m)]
    serve = [[sum(a != b for a, b in zip(v, tgt[j])) <= e[j] for j in range(m)] for v in vecs]
    lp = False; cr = False
    for lab in itertools.product(range(K), repeat=m):
        groups = [tuple(j for j in range(m) if lab[j] == l) for l in range(K)]
        if all(group_slack_lp(m, g, p, serve, len(vecs)) >= -1e-9 for g in groups): lp = True
        if all(group_ok_criterion(m, g, e, p) for g in groups): cr = True
    cnt += 1; bad += lp != cr
print(f"(1) {cnt} random cases (m <= 4, K <= 2): feasibility by LP and the grouping criterion disagree in {bad}")
bad2 = 0; cnt2 = 0; yes = 0
for trial in range(300):
    K = rng.choice((1, 2, 3)); n = 3 * K
    # random demands in (1/4, 1/2) with denominator 60 and total K
    while True:
        p = [Fr(rng.randint(16, 29), 60) for _ in range(n)]
        if sum(p) == K: break
    def groups_ok():
        for lab in itertools.product(range(K), repeat=n):
            if all(sum((p[j] for j in range(n) if lab[j] == l), Fr(0)) <= 1 for l in range(K)): return True
        return False
    def triples_ok():
        def rec(rem):
            if not rem: return True
            a = rem[0]
            for b, c in itertools.combinations(rem[1:], 2):
                if p[a] + p[b] + p[c] == 1 and rec([x for x in rem if x not in (a, b, c)]): return True
            return False
        return rec(list(range(n)))
    g = groups_ok(); t = triples_ok(); cnt2 += 1; bad2 += g != t; yes += g
print(f"(2) {cnt2} random instances with e = 0, 3K demands in (1/4,1/2), total K (K <= 3): K groups of demand <= 1 exist "
      f"iff a partition into triples of sum 1 exists: disagreements {bad2}; feasible instances {yes}")
