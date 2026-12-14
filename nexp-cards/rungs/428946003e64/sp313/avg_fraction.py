#!/usr/bin/env python3
"""Self-contained (python3 -I avg_fraction.py). For one r x m binary matrix W of rank r, the r-dimensional
subspaces U with W injective on U are the complements of ker W: exactly 2^(r(m-r)) of them, out of the
Gaussian binomial [m r]_2. So for ANY family, some U has at most the printed fraction of good maps.
Brute-force confirmation of the complement count for small (m, r)."""
from fractions import Fraction as F
from itertools import product
def gb(m, r):
    n = d = 1
    for i in range(r): n *= 2**(m-i) - 1; d *= 2**(r-i) - 1
    return n // d
def span(vs):
    s = {0}
    for v in vs: s |= {x ^ v for x in s}
    return frozenset(s)
def subspaces(m, r):
    out = set()
    for vs in product(range(1, 2**m), repeat=r):
        s = span(vs)
        if len(s) == 2**r: out.add(s)
    return out
ok = True
for m, r in [(3, 1), (4, 1), (4, 2), (5, 2)]:
    K = span([1 << i for i in range(m - r)])          # a fixed (m-r)-dimensional kernel
    subs = subspaces(m, r)
    good = sum(1 for U in subs if len(U & K) == 1)
    ok &= (len(subs) == gb(m, r) and good == 2**(r*(m-r)))
    print("brute m=%d r=%d subspaces=%d complements=%d formula=%d" % (m, r, len(subs), good, 2**(r*(m-r))))
for m, r in [(4, 1), (4, 2), (5, 2), (6, 3), (10, 3), (20, 5), (40, 20)]:
    print("m=%d r=%d fraction=%.4f" % (m, r, float(F(2**(r*(m-r)), gb(m, r)))))
print("ALL PASS" if ok else "FAIL")
