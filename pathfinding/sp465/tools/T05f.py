#!/usr/bin/env python3
"""SP465 T05f data: for one representative g of every class of 3-input functions, the chain D(g), D(g XOR x4), and whether D(g XOR x4 XOR y) = D(g XOR x4)
(from the T05d solver log, looked up by the class of g XOR x4). Memory: tables of 65,536 bytes and small lists. Run under fate."""
import numpy as np, itertools, re
D4 = np.load('out/depth4.npy'); D3 = np.load('out/depth3.npy')
perms = list(itertools.permutations(range(4))); negs = list(itertools.product((0, 1), repeat=4))
maps = [[sum((((t >> i) & 1) ^ ng[i]) << p[i] for i in range(4)) for t in range(16)] for p in perms for ng in negs]
def canon4(f):
    best = 1 << 20
    for m in maps:
        g = 0
        for t in range(16): g |= ((f >> m[t]) & 1) << t
        best = min(best, g, g ^ 0xFFFF)
    return best
res = {}
for line in open('out/T05d.log'):
    m = re.match(r'([0-9a-f]{4}) orbit (\d+) D\(f\)=(\d)  f XOR y at depth \d: (\w+)', line)
    if m: res[int(m.group(1), 16)] = m.group(4)
x4 = sum(1 << t for t in range(16) if t & 8)
seen = set()
print('g(3 inputs) | D(g) | D(g XOR x4) | step 1 | second fresh variable free?')
for g in range(256):
    lift = sum(((g >> (t & 7)) & 1) << t for t in range(16)); f = lift ^ x4; c = canon4(f)
    if c in seen: continue
    seen.add(c)
    dep = all(any(((g >> t) & 1) != ((g >> (t ^ (1 << i))) & 1) for t in range(8)) for i in range(3))
    if not dep: continue
    r = res.get(c, 'parity or not in list')
    print('%02x | %d | %d | %d | %s' % (g, D3[g], D4[f], int(D4[f]) - int(D3[g]), {'SAT': 'yes (step 2 = 0)', 'UNSAT': 'no (step 2 >= 1)'}.get(r, r)))
