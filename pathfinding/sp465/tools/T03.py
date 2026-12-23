#!/usr/bin/env python3
"""SP465 T03 (table): size of f(g1(x1,x2), g2(x3,x4)) against the composition bound, all 2-input f, g1, g2 depending on both inputs.
Bound: L(g1) + L(g2) if f is of AND / OR type (L(f) = 2), 2 (L(g1) + L(g2)) if f is of XOR type (L(f) = 4). Tables only. Run under fate."""
import numpy as np
L4 = np.load('out/fsize4.npy')
def tt(fn, k): return sum(fn(*[(t >> i) & 1 for i in range(k)]) << t for t in range(1 << k))
dep = lambda F: all(any(((F >> t) & 1) != ((F >> (t ^ (1 << i))) & 1) for t in range(4)) for i in range(2))
two = [F for F in range(16) if dep(F)]
L2 = lambda F: int(L4[tt(lambda a, b, c, d: (F >> (a | (b << 1))) & 1, 4)])
n = 0; bad = []
for F in two:
    for G1 in two:
        for G2 in two:
            g1 = lambda a, b: (G1 >> (a | (b << 1))) & 1; g2 = lambda a, b: (G2 >> (a | (b << 1))) & 1
            c = tt(lambda a, b, c_, d: (F >> (g1(a, b) | (g2(c_, d) << 1))) & 1, 4)
            bound = (L2(G1) + L2(G2)) * (L2(F) // 2); n += 1
            if int(L4[c]) != bound: bad.append(('%x' % F, '%x' % G1, '%x' % G2, bound, int(L4[c])))
print('triples', n, '| L(f(g1, g2)) different from the composition bound:', len(bad), bad[:10])
