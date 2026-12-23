#!/usr/bin/env python3
"""SP465 T05d: job list. For one representative f of every class of 4-input functions (under permuting inputs, negating inputs,
complementing the output) that depends on all four inputs and is not a parity: the 5-input truth table of f XOR y and the depth D(f).
Question per job: does f XOR y have a formula of depth D(f)? Memory: one array of 65,536 bytes plus small lists."""
import numpy as np, itertools
D4 = np.load('out/depth4.npy')
perms = list(itertools.permutations(range(4))); negs = list(itertools.product((0, 1), repeat=4))
maps = []
for p in perms:
    for ng in negs:
        maps.append([sum((((t >> i) & 1) ^ ng[i]) << p[i] for i in range(4)) for t in range(16)])
def canon(f):
    best = None
    for m in maps:
        g = 0
        for t in range(16): g |= ((f >> m[t]) & 1) << t
        for h in (g, g ^ 0xFFFF):
            if best is None or h < best: best = h
    return best
def depends_all(f): return all(any(((f >> t) & 1) != ((f >> (t ^ (1 << i))) & 1) for t in range(16)) for i in range(4))
par = sum((bin(t).count('1') & 1) << t for t in range(16))
seen = set(); todo = np.ones(65536, dtype=bool)
for f in range(65536):
    if not todo[f]: continue
    # mark the whole orbit as done
    orb = set()
    for m in maps:
        g = 0
        for t in range(16): g |= ((f >> m[t]) & 1) << t
        orb.add(g); orb.add(g ^ 0xFFFF)
    for g in orb: todo[g] = False
    r = min(orb)
    if not depends_all(r) or r in (par, par ^ 0xFFFF): continue
    tt5 = sum((((r >> (t & 15)) & 1) ^ (t >> 4)) << t for t in range(32))
    print('%04x %d %x %d' % (r, len(orb), tt5, int(D4[r])))
