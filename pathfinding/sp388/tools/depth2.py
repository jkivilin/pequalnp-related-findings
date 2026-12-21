"""Exact depth-<=2 gate count for all 4-input functions, by shortest paths (no SAT).

Model: unbounded fan-in AND and OR gates, literals (inputs and their negations) free, size = number of
gates, depth = number of gates on a longest input-output path (Rossman, arXiv 1508.07677, lines 21-23).
Depth <= 2 means: a literal (0 gates); one gate over literals (1 gate); or an OR of literals and ANDs of
literals, or an AND of literals and ORs of literals (1 + number of inner gates).
dist[f] = least number of cubes with at least 2 literals whose OR, together with any literals, is f
(breadth-first search over the 65,536 functions). The AND-of-ORs form of f has the cost of the
OR-of-ANDs form of NOT f (De Morgan). Usage: depth2.py OUT.npy   (255 = not applicable: constants)
"""
import collections
import itertools
import sys

import numpy as np

FULL = 0xFFFF
LIT = []
for i in range(4):
    p = sum(1 << r for r in range(16) if r >> i & 1)
    LIT += [p, FULL ^ p]
CUBES = []
for choice in itertools.product((None, 0, 1), repeat=4):
    k = sum(c is not None for c in choice)
    if k >= 2:
        t = FULL
        for i, c in enumerate(choice):
            if c is not None:
                t &= LIT[2 * i + (1 - c)]
        CUBES.append(t)
assert len(CUBES) == 72


def main():
    dist = np.full(65536, 99, dtype=np.int64)
    start = set()
    for m in range(256):
        f = 0
        for j in range(8):
            if m >> j & 1:
                f |= LIT[j]
        start.add(f)
    q = collections.deque()
    for f in start:
        dist[f] = 0
        q.append(f)
    while q:
        f = q.popleft()
        for c in CUBES:
            g = f | c
            if dist[g] > dist[f] + 1:
                dist[g] = dist[f] + 1
                q.append(g)
    assert dist.max() < 99
    size = np.full(65536, 255, dtype=np.uint8)
    for f in range(1, FULL):
        dnf, cnf = dist[f], dist[FULL ^ f]
        if f in LIT:
            size[f] = 0
        elif f in CUBES or (FULL ^ f) in CUBES or (dnf == 0) or (cnf == 0):
            size[f] = 1          # one AND or one OR over literals
        else:
            size[f] = 1 + min(dnf, cnf)
    np.save(sys.argv[1], size)
    print("depth <= 2 histogram:", sorted(collections.Counter(size[1:FULL].tolist()).items()))
    print("parity:", size[0x6996], " max:", int(size[1:FULL].max()))


if __name__ == "__main__":
    main()
