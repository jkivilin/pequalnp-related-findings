#!/usr/bin/env python3
"""Check of the sketch in DONE.md: for v : pairs of {0,1,2,3} -> {0..4} with v(ik) <= max(v(ij), v(jk)),
strict on all three perfect matchings => an apex vertex lies on the larger edge of every matching;
and no two such v, w have opposite strict directions on all three matchings."""
from itertools import product, permutations
P = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
I = {p: i for i, p in enumerate(P)}
M = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
def ed(a, b):
    return I[(min(a, b), max(a, b))]
ultra = []
for v in product(range(5), repeat=6):
    if all(v[ed(i, k)] <= max(v[ed(i, j)], v[ed(j, k)]) for i, j, k in permutations(range(4), 3)):
        ultra.append(v)
strict = []
for v in ultra:
    if all(v[I[e]] != v[I[f]] for e, f in M):
        big = [e if v[I[e]] > v[I[f]] else f for e, f in M]
        apex = [a for a in range(4) if all(a in b for b in big)]
        assert apex, v
        strict.append(tuple(+1 if v[I[e]] > v[I[f]] else -1 for e, f in M))
S = set(strict)
assert not any(tuple(-x for x in s) in S for s in S)
print(f"{len(ultra)} ultrametrics, {len(strict)} strict on all matchings, all with apex; no opposite pair: OK")
