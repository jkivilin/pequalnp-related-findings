#!/usr/bin/env python3
"""Project 270 rung 23, card dfe97e3a153f (needs numpy and scipy; python3 -I check.py).
Independent check of the answer on the card.  Unlike that answer's own check, the lists here range over ALL Boolean
vectors of length m, not only step vectors, so the reduction to steps is tested as well.
Target of j: t_j = ([j <= i])_{i<m}.  A list of K vectors succeeds for j if one of them is within Hamming distance
e_j of t_j.  Feasible iff some distribution on K-multisets of vectors gives success >= p_j for every j (an LP).
Criterion: every pairwise disjoint subfamily of the integer intervals I_j = {x in [0,m] : |x - j| <= e_j} has total
demand sum p_j <= K."""
import itertools, random
import numpy as np
from scipy.optimize import linprog
def feasible(m, K, e, p):
    vecs = list(itertools.product((0, 1), repeat=m))
    tgt = [tuple(1 if j <= i else 0 for i in range(m)) for j in range(m)]
    serve = [[sum(a != b for a, b in zip(v, tgt[j])) <= e[j] for j in range(m)] for v in vecs]
    lists = list(itertools.combinations_with_replacement(range(len(vecs)), K))
    # maximise t with  sum_L x_L [L serves j] >= p_j + t, x a distribution
    A = []; b = []
    for j in range(m):
        A.append([-1.0 if any(serve[v][j] for v in L) else 0.0 for L in lists] + [1.0]); b.append(-p[j])
    res = linprog(c=[0.0] * len(lists) + [-1.0], A_ub=A, b_ub=b, A_eq=[[1.0] * len(lists) + [0.0]], b_eq=[1.0],
                  bounds=[(0, None)] * len(lists) + [(None, None)], method="highs")
    return res.x[-1]
def criterion_slack(m, K, e, p):
    I = [(max(0, j - e[j]), min(m, j + e[j])) for j in range(m)]
    best = 0.0
    for S in range(1 << m):
        js = [j for j in range(m) if S >> j & 1]
        if all(I[a][1] < I[b][0] or I[b][1] < I[a][0] for a, b in itertools.combinations(js, 2)):
            best = max(best, sum(p[j] for j in js))
    return K - best
rng = random.Random(4); bad = 0; cnt = 0; tight = 0
for trial in range(400):
    m = rng.choice((2, 3, 4)); K = rng.choice((1, 2)) if m == 4 else rng.choice((1, 2, 3))
    e = [rng.randint(0, 2) for _ in range(m)]
    p = [rng.choice((0.0, 0.25, 0.5, 0.75, 1.0)) for _ in range(m)]
    slack = criterion_slack(m, K, e, p); t = feasible(m, K, e, p); cnt += 1
    ok_lp = t >= -1e-9; ok_cr = slack >= -1e-9
    tight += abs(slack) < 1e-9
    if ok_lp != ok_cr: bad += 1; print("MISMATCH", m, K, e, p, slack, t)
print(f"{cnt} random cases (m <= 4, K <= 3, all Boolean vectors allowed in the list): disagreements between the criterion "
      f"and exact feasibility: {bad}; cases exactly at the boundary: {tight}")
