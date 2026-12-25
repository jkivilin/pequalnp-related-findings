#!/usr/bin/env python3
"""SP470: monotone formula size (leaves) of every slice function of 6 inputs, read from the table of monotone sizes of all monotone 6-input functions ("hex size" per line; argument 1).
Prints, per k, the distribution of sizes, and how many slice functions have size at most 10 (for those, sp465 T07s-0003 proves De Morgan size = monotone size)."""
import sys, numpy as np
keys = []; vals = []
with open(sys.argv[1]) as fh:
    for l in fh:
        a = l.split(); keys.append(int(a[0], 16)); vals.append(int(a[1]))
keys = np.array(keys, dtype=np.uint64); vals = np.array(vals, dtype=np.uint8); o = np.argsort(keys); keys = keys[o]; vals = vals[o]
w = [bin(t).count('1') for t in range(64)]
for k in range(1, 6):
    pos = [t for t in range(64) if w[t] == k]; base = sum(1 << t for t in range(64) if w[t] > k)
    n = 1 << len(pos); a = np.arange(n, dtype=np.uint64); f = np.full(n, base, dtype=np.uint64)
    for j, t in enumerate(pos): f |= ((a >> np.uint64(j)) & np.uint64(1)) << np.uint64(t)
    idx = np.searchsorted(keys, f); assert (keys[idx] == f).all()
    s = vals[idx]; h = np.bincount(s, minlength=20)
    print('k = %d: %d slice functions; by monotone size:' % (k, n), {i: int(c) for i, c in enumerate(h) if c}, '| size <= 10:', int((s <= 10).sum()))
