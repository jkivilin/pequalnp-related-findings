#!/usr/bin/env python3
"""Project 270 rung 24, card dd44064eba3d (needs numpy and scipy; python3 -I check.py).
Each column j < m fixes a label in [K] before the draw; then one random Boolean vector is drawn per label (the law of
each label's vector is chosen by the designer); column j succeeds if its label's vector is within Hamming distance
e_j of t_j = ([j <= i])_{i<m}.  Claim: the best achievable minimum success probability is 1 / ceil(nu / K), nu the
largest number of pairwise disjoint integer intervals [j-e_j, j+e_j] clipped to [0,m].
Brute force: all K^m labelings; for each label an LP over laws on ALL Boolean vectors of length m."""
import itertools, random, math
import numpy as np
from scipy.optimize import linprog
def label_value(m, cols, e, vecs, serve):
    if not cols: return 1.0
    A = [[-1.0 if serve[v][j] else 0.0 for v in range(len(vecs))] + [1.0] for j in cols]
    res = linprog(c=[0.0] * len(vecs) + [-1.0], A_ub=A, b_ub=[0.0] * len(cols), A_eq=[[1.0] * len(vecs) + [0.0]], b_eq=[1.0],
                  bounds=[(0, None)] * len(vecs) + [(None, None)], method="highs")
    return res.x[-1]
def nu(m, e):
    I = [(max(0, j - e[j]), min(m, j + e[j])) for j in range(m)]; best = 0
    for S in range(1 << m):
        js = [j for j in range(m) if S >> j & 1]
        if all(I[a][1] < I[b][0] or I[b][1] < I[a][0] for a, b in itertools.combinations(js, 2)): best = max(best, len(js))
    return best
rng = random.Random(8); bad = 0; cnt = 0; hist = {}
for trial in range(150):
    m = rng.choice((2, 3, 4, 5)); K = rng.choice((1, 2, 3)); e = [rng.randint(0, 2) for _ in range(m)]
    vecs = list(itertools.product((0, 1), repeat=m))
    tgt = [tuple(1 if j <= i else 0 for i in range(m)) for j in range(m)]
    serve = [[sum(a != b for a, b in zip(v, tgt[j])) <= e[j] for j in range(m)] for v in vecs]
    cache = {}
    def val(cols):
        if cols not in cache: cache[cols] = label_value(m, cols, e, vecs, serve)
        return cache[cols]
    best = 0.0
    for lab in itertools.product(range(K), repeat=m):
        v = min(val(tuple(j for j in range(m) if lab[j] == l)) for l in range(K))
        best = max(best, v)
    n = nu(m, e); claim = 1.0 / math.ceil(n / K); cnt += 1; hist[(n, K)] = hist.get((n, K), 0) + 1
    if abs(best - claim) > 1e-7: bad += 1; print("MISMATCH", m, K, e, best, claim)
print(f"{cnt} random cases (m <= 5, K <= 3): optimum differs from 1/ceil(nu/K) in {bad} cases; (nu, K) pairs seen: {dict(sorted(hist.items()))}")
