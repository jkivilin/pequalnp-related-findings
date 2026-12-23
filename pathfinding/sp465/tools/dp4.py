#!/usr/bin/env python3
"""SP465 engine E-DP4: exact De Morgan formula depth (binary AND/OR, negated literals, constants) and exact MONOTONE formula
depth (no negated literals) of all functions of N <= 4 inputs, by closure level by level. Own code, numpy only.
MEMORY: bounded by construction. Tables are uint16 truth tables; the pairwise step is done in chunks of CH rows, each
temporary CH x len(known) x 2 bytes (at most 256 x 65,536 x 2 = 32 MB). Run only under fate with a cap (2 GB is ample).
Truth table index: bit t = value on the input with x_(i+1) = bit i of t. Output: out/depth{N}.npy, out/mdepth{N}.npy (255 = not reachable)."""
import numpy as np, sys
CH = 256
def closure(n, lits, maxd=8):
    R = 1 << n; F = 1 << R
    assert R <= 16
    depth = np.full(F, 255, dtype=np.uint8)
    depth[np.array(sorted(set(lits)), dtype=np.int64)] = 0
    for d in range(1, maxd + 1):
        known = np.nonzero(depth < 255)[0].astype(np.uint16)
        prev = np.nonzero(depth == d - 1)[0].astype(np.uint16)
        seen = np.zeros(F, dtype=bool)
        # a formula of depth d has one child of depth exactly d - 1 and another of depth <= d - 1
        for s in range(0, len(prev), CH):
            a = prev[s:s + CH, None]
            seen[(a & known[None, :]).ravel()] = True
            seen[(a | known[None, :]).ravel()] = True
        new = np.nonzero(seen & (depth == 255))[0]
        if len(new) == 0: break
        depth[new] = d
        if (depth < 255).all(): break
    return depth
if __name__ == "__main__":
    n = int(sys.argv[1]); R = 1 << n; full = (1 << R) - 1
    var = [sum(1 << t for t in range(R) if (t >> i) & 1) for i in range(n)]
    dm = closure(n, [0, full] + var + [v ^ full for v in var])
    mo = closure(n, [0, full] + var)
    np.save('out/depth%d.npy' % n, dm); np.save('out/mdepth%d.npy' % n, mo)
    print('n', n, 'De Morgan depth histogram:', {int(k): int(v) for k, v in zip(*np.unique(dm, return_counts=True))})
    print('n', n, 'monotone depth histogram (255 = not monotone):', {int(k): int(v) for k, v in zip(*np.unique(mo, return_counts=True))})
