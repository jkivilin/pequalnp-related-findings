"""Independent count of K* x Gal orbits of m-dim subspaces of GF(2^n) (n = 4, 6, 8)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import IRRED, mul, inv
n = int(sys.argv[1]); poly = IRRED[n]; m = n // 2


def span(vs):
    s = {0}
    for v in vs:
        if v not in s:
            s |= {x ^ v for x in s}
    return frozenset(s)


subs = set()
others = range(2, 1 << n)
for vs in itertools.combinations(others, m - 1):
    S = span((1,) + vs)
    if len(S) == 1 << m:
        subs.add(S)
print("subspaces containing 1:", len(subs))
seen, orbits = set(), 0
for S in subs:
    if S in seen:
        continue
    orbits += 1
    for u in S:
        if u == 0:
            continue
        ui = inv(u, n, poly)
        T = frozenset(mul(ui, x, n, poly) for x in S)
        for i in range(n):
            seen.add(T)
            T = frozenset(mul(x, x, n, poly) for x in T)
print("orbits under K* x Gal:", orbits)
