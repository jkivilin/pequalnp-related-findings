#!/usr/bin/env python3
"""Project 268, interval family (self-contained, independent of the C programs): recompute the gap d, D(e) and I(e)
for explicit instances.  Columns 0..m-1; A_j is given as a hex bitmask (bit b = element b) and must lie in {j..m-1};
need(G) = (m - min G) - |intersection of A_j over G|."""
import itertools
def pc(x): return bin(x).count("1")
def partitions(items):
    if not items: yield []; return
    first, rest = items[0], items[1:]
    for k in range(len(rest) + 1):
        for comb in itertools.combinations(rest, k):
            others = [x for x in rest if x not in comb]
            for p in partitions(others): yield [[first] + list(comb)] + p
def study(name, hexes, e):
    A = [int(h, 16) for h in hexes]; m = len(A); full = (1 << m) - 1
    assert all(A[j] >> j << j == A[j] for j in range(m)), "support outside the suffix"
    def need(G):
        cur = full
        for j in G: cur &= A[j]
        return (m - min(G)) - pc(cur)
    d = max(pc(A[a] & A[b]) - (m - a - need(range(a, b + 1))) for a in range(m) for b in range(a, m))
    D = min(len(p) for p in partitions(list(range(m))) if all(need(G) <= e for G in p))
    def I(lim):
        best = [0] + [10 ** 6] * m
        for j in range(1, m + 1):
            for a in range(j):
                if need(range(a, j)) <= lim: best[j] = min(best[j], best[a] + 1)
        return best[m]
    print(f"{name}: m = {m}, e = {e}: gap d = {d}, D(e) = {D}, I(e) = {I(e)}, I(e+1) = {I(e + 1)}")
study("witness 1", "48 d6 7c f8 f0 e0 c0 80".split(), 6)
study("witness 2", "d6 ba d4 38 f0 e0 c0 80".split(), 4)
study("witness 3", ['2b8', '1e0', '2b8', '1e0', '200', '1e0', '200', '200', '200', '200'], 5)
