#!/usr/bin/env python3
"""Exact check of the dead-end bound (DONE.md, Proposition 1.1).

Rows are subsets of a tape universe, each accepting >= 2/3 of it.  Probes are
the selectors "print an earlier tape".  A row is unhit while it rejects every
tape chosen so far.  The adversary picks any unhit row; the tape is uniform on
that row's accepted set.  alive(U, j) = max over adversaries of the probability
that some row is still unhit after j more steps.  Claim: alive(all, j) <= 2^(m-j)
for 2^m rows.  All arithmetic is in exact rationals.
"""
import random
import sys
from fractions import Fraction
from functools import lru_cache


def check(zero_sets, ntapes, depth):
    nrows = len(zero_sets)
    acc = [[y for y in range(ntapes) if y not in z] for z in zero_sets]
    for a in acc:
        assert 3 * len(a) >= 2 * ntapes
    # keep[y] = bitmask of rows that reject tape y
    keep = [sum(1 << w for w in range(nrows) if y in zero_sets[w]) for y in range(ntapes)]

    @lru_cache(maxsize=None)
    def alive(mask, j):
        if mask == 0:
            return Fraction(0)
        if j == 0:
            return Fraction(1)
        best = Fraction(0)
        for w in range(nrows):
            if mask >> w & 1:
                tot = sum((alive(mask & keep[y], j - 1) for y in acc[w]), Fraction(0))
                best = max(best, tot / len(acc[w]))
        return best

    full = (1 << nrows) - 1
    out = []
    for j in range(depth + 1):
        v = alive(full, j)
        bound = Fraction(nrows, 2 ** j)
        assert v <= bound, (j, v, bound)
        out.append((j, v, bound))
    return out


def main():
    rng = random.Random(131)
    worst = {}
    systems = 0
    for (m, r, trials, depth) in [(3, 4, 300, 8), (4, 4, 40, 9), (3, 5, 60, 8)]:
        ntapes = 2 ** r
        zmax = ntapes // 3
        for t in range(trials):
            kind = t % 3
            if kind == 0:      # random zero sets of maximal size
                zs = [frozenset(rng.sample(range(ntapes), zmax)) for _ in range(2 ** m)]
            elif kind == 1:    # nested zero sets (the chain pattern of long histories)
                zs = [frozenset(range(rng.randint(0, zmax))) for _ in range(2 ** m)]
            else:              # zero sets drawn from a small common pool
                pool = rng.sample(range(ntapes), min(ntapes, zmax + 2))
                zs = [frozenset(rng.sample(pool, rng.randint(0, zmax))) for _ in range(2 ** m)]
            res = check(zs, ntapes, depth)
            systems += 1
            for j, v, b in res:
                key = (m, r, j)
                if key not in worst or v / b > worst[key][0] / worst[key][1]:
                    worst[key] = (v, b)
    print("systems checked:", systems, "- bound alive <= 2^(m-j) held in all")
    for key in sorted(worst):
        v, b = worst[key]
        print("m=%d r=%d j=%d  max alive = %-12s (%.5f)  bound = %s" % (key + (v, float(v), b)))


if __name__ == "__main__":
    main()
