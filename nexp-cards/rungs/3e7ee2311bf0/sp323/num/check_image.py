#!/usr/bin/env python3
"""python3 -I check_image.py n hfile 'r1 r2 r3' 'B columns': recount |H meet phi(diag(B,B,B)(G))| off 0, independently
of climb.c (K = GF(2^n) in the polynomial basis of cand.py; r_i are the rows of phi, 3 ints each)."""
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__file__))
from cand import fmul

n = int(sys.argv[1]); H = set(np.fromfile(sys.argv[2], dtype="<u4").tolist()); H.discard(0)
rows = [list(map(int, r.split())) for r in sys.argv[3].split(",")]; cols = list(map(int, sys.argv[4].split()))
q = 1 << n
Bt = [0] * q
for x in range(q):
    for i in range(n):
        if x >> i & 1: Bt[x] ^= cols[i]
assert len(set(Bt)) == q, "B singular"
cnt = 0; pts = []
for x in range(q):
    X = Bt[x]
    for y in range(q):
        if x == 0 and y == 0: continue
        Y = Bt[y]; Z = Bt[x & y]
        c = [fmul(r[0], X, n) ^ fmul(r[1], Y, n) ^ fmul(r[2], Z, n) for r in rows]
        v = c[0] | c[1] << n | c[2] << (2 * n)
        if v in H: cnt += 1; pts.append((x, y))
print("f =", cnt, "pairs (x,y):", pts[:20])
