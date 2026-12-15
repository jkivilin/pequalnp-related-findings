#!/usr/bin/env python3
"""Self-contained apart from importing nothing: writes all distinct K3 images at n = 2 as 64-bit masks
(bit v-1... no: bit v for point v; bit 0 = the zero point is never set). Uses the same construction as
s1_small.images_K3 (copied)."""
import itertools, sys
import numpy as np
POLY = {2: 0x7}
def gf_mul(a, b, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= POLY[n]
    return r
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
n = 2; q = 4
M = [[gf_mul(a, b, n) for b in range(q)] for a in range(q)]
Bs = []
for cols in itertools.product(range(1, q), repeat=n):
    if rank(list(cols)) < n: continue
    Bs.append([0 ^ (cols[0] if x & 1 else 0) ^ (cols[1] if x & 2 else 0) for x in range(q)])
rows = [r for r in itertools.product(range(q), repeat=3) if any(r)]
def det(R):
    m = lambda a, b: M[a][b]
    return (m(R[0][0], m(R[1][1], R[2][2]) ^ m(R[1][2], R[2][1])) ^ m(R[0][1], m(R[1][0], R[2][2]) ^ m(R[1][2], R[2][0]))
            ^ m(R[0][2], m(R[1][0], R[2][1]) ^ m(R[1][1], R[2][0])))
masks = set()
for R in itertools.product(rows, repeat=3):
    if det(R) == 0: continue
    for B in Bs:
        mask = 0
        for x in range(q):
            for y in range(q):
                if x == 0 and y == 0: continue
                s = (B[x], B[y], B[x & y])
                c = [M[r[0]][s[0]] ^ M[r[1]][s[1]] ^ M[r[2]][s[2]] for r in R]
                mask |= 1 << (c[0] | c[1] << n | c[2] << 2 * n)
        masks.add(mask)
sys.stderr.write("distinct K3 images n=2: %d\n" % len(masks))
for m in sorted(masks): print("%x" % m)
