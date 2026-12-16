"""D(E) for a simple family of divisors at larger n: all places of degree <= k with
multiplicity 1, places of degree k+1 as long as they fit, the rest of the degree
spread as extra multiplicity over the 3 degree-1 places.  D(E) = P of the explicit
basis (construct.py), a lower bound for max P.  usage: python3 -I bigfamily.py n..."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from construct import nplaces, D_count
from math import comb, log2

for n in map(int, sys.argv[1:]):
    m = n // 2
    best = (0, None)
    for k in range(1, 20):
        dm = []
        tot = 0
        for d in range(1, k + 1):
            for _ in range(nplaces(d)):
                dm.append([d, 1])
                tot += d
        if tot > n:
            continue
        for _ in range(nplaces(k + 1)):
            if tot + k + 1 <= n:
                dm.append([k + 1, 1])
                tot += k + 1
        i = 0
        while tot < n:
            dm[i % 3][1] += 1
            tot += 1
            i += 1
        v = D_count([tuple(x) for x in dm], m)
        if v > best[0]:
            best = (v, k)
    print(f"n={n}: D(E) = {best[0]:.4g} (k={best[1]}), log2 D = {log2(best[0]):.1f}, log_n D = {log2(best[0]) / log2(n):.2f}, "
          f"n/log2 n = {n / log2(n):.1f}, upper bound 2^(n/2+1) has log2 = {n // 2 + 1}")
