"""Exact De Morgan formula size (number of leaves; AND/OR of fan-in 2; literals at leaves, NOT free)
for all functions of n inputs. E[L] = functions of minimal size exactly L; a function of minimal size L is
g AND h or g OR h with minimal sizes i and L - i. Constants are excluded (size undefined here).
Usage: fsize.py N OUT.npy   (prints the histogram; OUT[f] = size, 0 for the two constants)
"""
import sys

import numpy as np

n = int(sys.argv[1])
R = 1 << n
NF = 1 << R
full = NF - 1
size = np.zeros(NF, dtype=np.uint8)
E = {1: []}
for i in range(n):
    p = sum(1 << r for r in range(R) if r >> i & 1)
    for f in (p, full ^ p):
        size[f] = 1
        E[1].append(f)
E[1] = np.array(sorted(E[1]), dtype=np.uint32)
found = len(E[1])
L = 1
while found < NF - 2:
    L += 1
    new = np.zeros(NF, dtype=bool)
    for i in range(1, L // 2 + 1):
        A, B = E.get(i), E.get(L - i)
        if A is None or B is None or len(A) == 0 or len(B) == 0:
            continue
        for lo in range(0, len(A), 1000):
            blk = A[lo:lo + 1000, None]
            new[(blk & B[None, :]).ravel()] = True
            new[(blk | B[None, :]).ravel()] = True
    new[0] = new[full] = False
    new &= size == 0
    E[L] = np.nonzero(new)[0].astype(np.uint32)
    size[E[L]] = L
    found += len(E[L])
    print("size", L, "new functions", len(E[L]), "found", found, flush=True)
np.save(sys.argv[2], size)
