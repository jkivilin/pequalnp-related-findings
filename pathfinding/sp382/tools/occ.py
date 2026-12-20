"""Minimum number of occurrences of one variable in a De Morgan formula, for all 4-input functions.

occ_i(f) = least number of leaves on x_i (positive or negated) over all formulas computing f, the other
variables unrestricted. Then for any formula the leaf vector a satisfies a_i >= occ_i(f), so
PV(f) >= product of occ_i(f): a lower bound on the product of valences.
Level-wise closure for variable 0: level 0 = functions not depending on x_0 (constants included as
harmless building blocks); level k = g AND/OR h with levels a + b = k, closed under combination with
level 0. Other variables by renaming.
Usage: occ.py OUT.npy   (OUT[i][f] = occ_i(f); the two constants get 0)
"""
import itertools
import sys

import numpy as np

n, R, NF = 4, 16, 1 << 16
full = NF - 1
proj = [sum(1 << r for r in range(R) if r >> i & 1) for i in range(n)]


def combine(A, B, mark):
    for lo in range(0, len(A), 512):
        blk = A[lo:lo + 512, None]
        mark[(blk & B[None, :]).ravel()] = True
        mark[(blk | B[None, :]).ravel()] = True


def occ0():
    lev = np.full(NF, 255, dtype=np.uint8)
    f = np.arange(NF, dtype=np.uint32)
    indep = ((f >> 1) & 0x5555) == (f & 0x5555)          # f(x with x_0 = 1) = f(x with x_0 = 0)
    lev[indep] = 0
    E = {0: np.nonzero(indep)[0].astype(np.uint32)}
    k = 0
    while (lev == 255).any():
        k += 1
        mark = np.zeros(NF, dtype=bool)
        if k == 1:
            mark[proj[0]] = mark[full ^ proj[0]] = True
        for a in range(1, k // 2 + 1):
            combine(E[a], E[k - a], mark)
        mark &= lev == 255
        cur = np.nonzero(mark)[0].astype(np.uint32)
        lev[cur] = k
        frontier = cur
        while len(frontier):
            mark = np.zeros(NF, dtype=bool)
            combine(frontier, E[0], mark)
            mark &= lev == 255
            frontier = np.nonzero(mark)[0].astype(np.uint32)
            lev[frontier] = k
        E[k] = np.nonzero(lev == k)[0].astype(np.uint32)
        print("level", k, "functions", len(E[k]), flush=True)
    return lev


def swap(f, i):
    """Table of f with variables 0 and i exchanged."""
    if i == 0:
        return f
    g = np.zeros_like(f)
    for r in range(R):
        b0, bi = r & 1, r >> i & 1
        s = r if b0 == bi else r ^ 1 ^ (1 << i)
        g |= ((f >> s) & 1) << r
    return g


def main():
    lev = occ0()
    f = np.arange(NF, dtype=np.uint32)
    out = np.zeros((n, NF), dtype=np.uint8)
    for i in range(n):
        out[i] = lev[swap(f, i)]
    np.save(sys.argv[1], out)
    print("max occurrences per variable", int(out.max()))


if __name__ == "__main__":
    main()
