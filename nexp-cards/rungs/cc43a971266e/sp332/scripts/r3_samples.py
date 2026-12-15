#!/usr/bin/env python3
"""Sample drch13's shape [[D + W, u], [v, 0]] (D invertible constant diagonal,
W symmetric weighted adjacency with w_ij at (i,j) and (j,i)) with random
small integer D, u, v; count how many pass the exact check (claim: none)."""
import random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck
rng = random.Random(11)
passed = 0
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
fails = {}
for it in range(N):
    D = [rng.choice([-3, -2, -1, 1, 2, 3]) for _ in range(5)]
    u = [rng.randint(-3, 3) for _ in range(5)]
    v = [rng.randint(-3, 3) for _ in range(5)]
    rows = [[(D[i] if i == j else "w%d%d" % (min(i, j), max(i, j))) for j in range(5)] + [u[i]]
            for i in range(5)]
    rows.append(v + [0])
    ok, lines, _ = ck.check(ck.parse_matrix(rows), verbose=False)
    passed += ok
    for l in lines:
        if l.startswith("star") and "NONZERO" in l:
            fails["star"] = fails.get("star", 0) + 1
            break
print("R3 shape: %d samples, %d pass; samples with a nonzero star: %d" % (N, passed, fails.get("star", 0)))
