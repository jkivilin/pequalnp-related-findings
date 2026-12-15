#!/usr/bin/env python3
"""python3 -I check_sub4.py: at n = 2 (FULL class), every 4-dimensional subspace of F2^6 is avoided by some
image (exhaustive over all 4-dim subspaces, via the rank oracle of s1_small.py, copied)."""
import itertools
import numpy as np
def rank(vs):
    piv = {}
    for v in vs:
        v = int(v)
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
def avoided(H):
    N = 64; inH = np.zeros(N, dtype=bool); inH[list(H)] = True; inH[0] = True
    free = [v for v in range(1, N) if not inH[v]]; d = np.arange(N)
    for a, b, c in itertools.combinations(free, 3):
        if rank([a, b, c]) < 3: continue
        m = ~inH[d] & ~inH[d ^ a] & ~inH[d ^ b] & ~inH[d ^ c]
        if rank([a, b, c] + list(np.flatnonzero(m))) == 6: return True
    return False
subs = set()
for basis in itertools.combinations(range(1, 64), 4):
    if rank(basis) < 4: continue
    s = {0}
    for v in basis: s |= {x ^ v for x in s}
    subs.add(frozenset(s - {0}))
print("4-dim subspaces:", len(subs))
bad = [s for s in subs if not avoided(s)]
print("4-dim subspaces hitting every image:", len(bad))
