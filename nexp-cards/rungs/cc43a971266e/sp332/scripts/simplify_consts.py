#!/usr/bin/env python3
"""Try small constants on the K cells of a solution pattern; keep the
first assignment that passes the exact check (prefers all ones)."""
import itertools, json, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck
rows = json.load(open(sys.argv[1]))
Kcells = [(r, c) for r, row in enumerate(rows) for c, x in enumerate(row)
          if not (isinstance(x, str) and x.startswith("w")) and ck.parse_cell(x)[1] != 0]
print("K cells:", len(Kcells))
for vals in itertools.product([1, -1, 2], repeat=len(Kcells)):
    new = [list(r) for r in rows]
    for (r, c), v in zip(Kcells, vals):
        new[r][c] = v
    ok, _, _ = ck.check(ck.parse_matrix(new), verbose=False)
    if ok:
        print("PASS with", vals)
        json.dump(new, open(sys.argv[2], "w"))
        break
