#!/usr/bin/env python3
"""Project 270 rung 22, card 7d3c64bf901a (needs numpy and scipy for part (b); python3 -I sunflower.py).
Check of the reply claiming that a one-sided quadric (a real polynomial P of degree <= 2 in the counts c in {0..4}^m,
P <= 0 whenever some c_i = 0) cannot be positive on the three 'good' points of a 3-sunflower.
(a) exact check of the moment identity: for sets A_l = core + petal E_l, good points G_l (4 on A_l, 1 elsewhere) and
    bad points B_l (4 on the core, 0 on E_l, 3 on the other petals, 1 elsewhere), every monomial of degree <= 2 has
    the same sum over {G_1,G_2,G_3} and {B_1,B_2,B_3}; checked over many random sunflowers in integers.
(b) linear-programming cross-check for m = 3 and m = 4: maximise t subject to P(G_l) >= t for the three good points
    and P(x) <= 0 on all points of {0..4}^m with a zero coordinate, coefficients bounded; the optimum should be 0.
(c) the counting consequence: least number of one-sided quadrics needed to cover the middle layer, from the
    3-sunflower-free bound 3 * sum_{j <= m/3} C(m, j) quoted in the reply (bound not re-proved here)."""
import itertools, random
from math import comb
rng = random.Random(9); bad = 0; cnt = 0
for _ in range(2000):
    m = rng.randint(3, 12)
    perm = list(range(m)); rng.shuffle(perm)
    pet = rng.randint(1, m // 3); core = rng.randint(0, m - 3 * pet)
    E = [perm[i * pet:(i + 1) * pet] for i in range(3)]; Bc = perm[3 * pet:3 * pet + core]
    G = []; Bp = []
    for l in range(3):
        g = [1] * m; b = [1] * m
        for i in Bc: g[i] = 4; b[i] = 4
        for i in E[l]: g[i] = 4; b[i] = 0
        for l2 in range(3):
            if l2 != l:
                for i in E[l2]: b[i] = 3
        G.append(g); Bp.append(b)
    for i in range(m):
        cnt += 1; bad += sum(g[i] for g in G) != sum(b[i] for b in Bp)
        for j in range(i, m):
            cnt += 1; bad += sum(g[i] * g[j] for g in G) != sum(b[i] * b[j] for b in Bp)
    assert all(0 in b for b in Bp) and all(0 not in g for g in G)
print(f"(a) {cnt} monomial sums over 2000 random sunflowers: mismatches {bad}")
try:
    import numpy as np
    from scipy.optimize import linprog
    for m in (3, 4):
        mons = [()] + [(i,) for i in range(m)] + [(i, j) for i in range(m) for j in range(i, m)]
        def feat(x): return [1.0 if not mo else float(np.prod([x[i] for i in mo])) for mo in mons]
        good = [[4 if i == l else 1 for i in range(m)] for l in range(3)]     # petals {0},{1},{2}, empty core
        A = []; b = []
        for x in itertools.product(range(5), repeat=m):
            if 0 in x: A.append(feat(x) + [0.0]); b.append(0.0)
        for g in good: A.append([-v for v in feat(g)] + [1.0]); b.append(0.0)   # t - P(g) <= 0
        res = linprog(c=[0.0] * len(mons) + [-1.0], A_ub=A, b_ub=b, bounds=[(-1, 1)] * len(mons) + [(None, None)], method="highs")
        print(f"(b) m = {m}: largest t with P >= t on the three good points and P <= 0 on the zero-touching points: {res.x[-1]:.3e}")
except ImportError:
    print("(b) skipped: numpy/scipy not available")
for m in (30, 60, 120, 240, 480):
    free = 3 * sum(comb(m, j) for j in range(m // 3 + 1))
    print(f"(c) m = {m}: middle layer {comb(m, m // 2):.3e}, sunflower-free bound {free:.3e}, pieces needed >= {comb(m, m // 2) / free:.3e}")
