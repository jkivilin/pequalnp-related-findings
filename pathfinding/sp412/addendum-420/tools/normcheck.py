#!/usr/bin/env python3
"""SP420: numerical check of Lemma 1. For m = 2..9 and t = 1..6: the spectral norm of
M_c = (w^(c<x,y>)) against (2 cos(pi/(2m)))^t for every c != 0; and for t <= 3, m <= 5 the exact
maximum over all rectangles of |#ones - |A||B|/m| against the lemma's bound. Self-contained (numpy)."""
import itertools, math
import numpy as np

worst = 0.0
for m in range(2, 10):
    w = np.exp(2j * np.pi / m)
    for t in range(1, 7):
        xs = list(itertools.product([0, 1], repeat=t))
        ip = np.array([[sum(a * b for a, b in zip(x, y)) for y in xs] for x in xs])
        bound = (2 * math.cos(math.pi / (2 * m))) ** t
        for c in range(1, m):
            nrm = np.linalg.norm(w ** (c * ip), 2)
            assert nrm <= bound * (1 + 1e-9), (m, t, c, nrm, bound)
            worst = max(worst, nrm / bound)
print("norm check OK for m = 2..9, t = 1..6; largest ratio norm/bound =", round(worst, 6))
for m in range(2, 6):
    for t in range(1, 4):
        xs = list(itertools.product([0, 1], repeat=t)); n = len(xs)
        f = np.array([[1 if sum(a * b for a, b in zip(x, y)) % m == 0 else 0 for y in xs] for x in xs])
        best = 0.0
        g = f - 1.0 / m
        for amask in range(1, 1 << n):
            rows = [i for i in range(n) if amask >> i & 1]
            colsum = g[rows].sum(axis=0)
            for bmask in range(1, 1 << n):
                cols = [j for j in range(n) if bmask >> j & 1]
                lhs = abs(colsum[cols].sum()) / math.sqrt(len(rows) * len(cols))
                best = max(best, lhs / ((1 - 1 / m) * (2 * math.cos(math.pi / (2 * m))) ** t))
        assert best <= 1 + 1e-9, (m, t, best)
        print(f"m={m} t={t}: max over ALL rectangles of deviation / bound = {best:.4f}")
print("rectangle check OK")
