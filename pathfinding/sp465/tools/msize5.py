#!/usr/bin/env python3
"""SP465 T07s: monotone formula size (leaves; AND / OR of fan-in 2; no constants) of all monotone functions of 5 inputs, by closure by size. Control: 7,579 non-constant monotone functions (Dedekind 7,581 - 2).
Writes out/msize5.txt: one line "truthtable_hex size" per function."""
n = 5; R = 32
var = [sum(1 << t for t in range(R) if (t >> i) & 1) for i in range(n)]
msize = {v: 1 for v in var}; by = {1: list(var)}; k = 1
while len(msize) < 7579:
    k += 1; new = set()
    for i in range(1, k // 2 + 1):
        A, B = by.get(i, ()), by.get(k - i, ())
        for a in A:
            for b in B:
                c = a & b
                if c not in msize: new.add(c)
                c = a | b
                if c not in msize: new.add(c)
    for c in new: msize[c] = k
    by[k] = list(new)
    print('size', k, 'new functions', len(new), 'total', len(msize), flush=True)
open('out/msize5.txt', 'w').write(''.join('%08x %d\n' % (f, s) for f, s in sorted(msize.items())))
from collections import Counter
print('distribution', sorted(Counter(msize.values()).items()))
