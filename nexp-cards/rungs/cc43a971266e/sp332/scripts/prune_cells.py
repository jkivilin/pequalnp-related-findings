#!/usr/bin/env python3
"""Greedy: replace cells by 0 one at a time while the exact check still
passes; several random orders, keep the sparsest result."""
import json, random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck
rows = json.load(open(sys.argv[1]))
n = len(rows)
best = None
for seed in range(int(sys.argv[3]) if len(sys.argv) > 3 else 20):
    rng = random.Random(seed)
    cur = [list(r) for r in rows]
    cells = [(r, c) for r in range(n) for c in range(n) if cur[r][c] != 0]
    rng.shuffle(cells)
    for (r, c) in cells:
        old = cur[r][c]
        cur[r][c] = 0
        ok, _, _ = ck.check(ck.parse_matrix(cur), verbose=False)
        if not ok:
            cur[r][c] = old
    nz = sum(1 for r in range(n) for c in range(n) if cur[r][c] != 0)
    if best is None or nz < best[0]:
        best = (nz, cur)
        print("seed %d: %d nonzero cells" % (seed, nz), flush=True)
json.dump(best[1], open(sys.argv[2], "w"))
for r in best[1]:
    print(" ".join("%4s" % x for x in r))
