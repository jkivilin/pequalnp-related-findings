#!/usr/bin/env python3
"""SP465 template T07s: does allowing negated leaves ever reduce the formula SIZE (number of leaves, AND / OR of fan-in 2) of a monotone function?  n = 3, 4 by tables.
De Morgan sizes: out/fsize3.npy, out/fsize4.npy (exact tables for all functions, indexed by truth table). Monotone sizes: closure by size computed here (own code).
Constants are not allowed as leaves in either model here; the two constant functions are skipped."""
import numpy as np, sys
def run(n):
    R = 1 << n; ALL = (1 << R) - 1
    var = [sum(1 << t for t in range(R) if (t >> i) & 1) for i in range(n)]
    L = np.load('out/fsize%d.npy' % n)
    msize = {v: 1 for v in var}; by = {1: set(var)}
    k = 1
    # all monotone functions: closure until no new function appears for n more sizes than the current maximum bound
    total = {3: 20, 4: 168}[n] - 2            # Dedekind number minus the two constants
    while len(msize) < total:
        k += 1; new = set()
        for i in range(1, k // 2 + 1):
            for a in by.get(i, ()):
                for b in by.get(k - i, ()):
                    for c in (a & b, a | b):
                        if c not in msize and c not in new: new.add(c)
        for c in new: msize[c] = k
        by[k] = new
    worse = [(f, int(L[f]), m) for f, m in msize.items() if int(L[f]) < m]
    bad = [(f, int(L[f]), m) for f, m in msize.items() if int(L[f]) > m]
    print('n =', n, '| monotone non-constant functions:', len(msize), '| largest monotone size:', max(msize.values()),
          '| functions with De Morgan size < monotone size:', len(worse), '| table inconsistencies (De Morgan > monotone):', len(bad))
    for f, a, b in sorted(worse)[:10]: print('   f = %0*x  De Morgan %d  monotone %d' % (R // 4, f, a, b))
for n in (3, 4): run(n)
