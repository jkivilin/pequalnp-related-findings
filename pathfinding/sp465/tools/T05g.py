#!/usr/bin/env python3
"""SP465 T05g: for every 3-input g depending on all inputs, compare D(g XOR y) with size-based predictions. Tables only. Run under fate."""
import numpy as np, math
D4 = np.load('out/depth4.npy'); D3 = np.load('out/depth3.npy'); L4 = np.load('out/fsize4.npy')
L3 = np.load('out/fsize3.npy')
x4 = sum(1 << t for t in range(16) if t & 8)
cl = lambda v: math.ceil(math.log2(v))
tot = 0; okA = okB = okC = 0; bad = []
for g in range(256):
    if not all(any(((g >> t) & 1) != ((g >> (t ^ (1 << i))) & 1) for t in range(8)) for i in range(3)): continue
    f = sum(((g >> (t & 7)) & 1) << t for t in range(16)) ^ x4
    d, dg, lg, lf = int(D4[f]), int(D3[g]), int(L3[g]), int(L4[f])
    tot += 1
    A = max(dg + 1, cl(2 * lg + 2)); B = cl(lf); C = max(dg, cl(lf))
    okA += (d == A); okB += (d == B); okC += (d == C)
    if d != B: bad.append('%02x: D(g)=%d L(g)=%d L(g^y)=%d D(g^y)=%d' % (g, dg, lg, lf, d))
print('3-input g depending on all inputs:', tot)
print('A: D(g XOR y) = max(D(g) + 1, ceil(log2(2 L(g) + 2))) holds for', okA)
print('B: D(g XOR y) = ceil(log2 L(g XOR y)) holds for', okB)
print('C: D(g XOR y) = max(D(g), ceil(log2 L(g XOR y))) holds for', okC)
print('exceptions to B (first 12):', bad[:12])
