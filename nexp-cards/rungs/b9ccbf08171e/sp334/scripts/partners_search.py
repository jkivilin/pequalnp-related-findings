#!/usr/bin/env python3
"""Max rank-one partner counts over bases: exhaustive for n = 4 (all unordered bases), random
sampling plus single-vector-change hill-climb for n = 6, 8.  Usage: python3 -I partners_search.py N ITER"""
import sys, os, random, io, contextlib
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf2n import GF, rank  # noqa
from partners import analyse  # noqa


def score(F, u):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        pc = analyse(F, u, 'x')
    tot = [a + b for a, b in pc]
    return sum(tot), max(tot), sum(a for a, b in pc), sum(b for a, b in pc)


n, it = int(sys.argv[1]), int(sys.argv[2])
F = GF(n)
best_tot = best_max = None
if n == 4:
    hist = {}
    for u in combinations(range(1, 16), 4):
        if rank(list(u)) != 4:
            continue
        s = score(F, list(u))
        hist[s[:2]] = hist.get(s[:2], 0) + 1
    print("n=4 exhaustive over all unordered bases: (total pairs, max per centre) -> #bases")
    for k in sorted(hist):
        print("  ", k, hist[k])
else:
    rng = random.Random(4242 + n)
    bt, bm = (0, None), (0, None)
    for r in range(it):
        while True:
            u = [rng.getrandbits(n) for _ in range(n)]
            if rank(u) == n:
                break
        s = score(F, u)
        # hill-climb on total
        improved = True
        steps = 0
        while improved and steps < 30:
            improved = False
            steps += 1
            for _ in range(3 * n):
                v = list(u)
                v[rng.randrange(n)] = rng.getrandbits(n)
                if rank(v) != n:
                    continue
                s2 = score(F, v)
                if s2[0] > s[0]:
                    u, s, improved = v, s2, True
                    break
        if s[0] > bt[0]:
            bt = (s[0], s)
            print(f"  restart {r}: total {s[0]} (image {s[2]}, kernel {s[3]}), max/centre {s[1]}", flush=True)
        if bm[1] is None or s[1] > bm[0]:
            bm = (s[1], s)
    print(f"n={n}: best total found {bt[0]}, best max/centre found {bm[0]} [search, lower bound only]")
