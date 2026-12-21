#!/usr/bin/env python3
"""Depth-2 graph with n + b*J edges: n inputs hashed into b buckets (level 1); for each
dyadic scale K in [a, b/2] the buckets are hashed into K group vertices (level 2).
For a random k-subset X of the inputs, s(X) >= number of groups (in the hashing of the
scale K with K <= k < 2K) holding at least two distinct X-buckets: the sets
{group vertex} + {x, bucket(x)} are disjoint across groups and a separating set must meet
each such set. This script estimates the mean of that lower bound divided by k."""
import random, sys
def run(n, b, a, trials, rng):
    assert n % b == 0
    scales = []
    K = 1
    while K < a: K *= 2
    while K <= b // 2:
        scales.append(K); K *= 2
    edges = n + b * len(scales)
    worst = 1.0
    for K in scales:
        for k in sorted({K, (3 * K) // 2, 2 * K - 1}):
            tot = 0
            for _ in range(trials):
                X = rng.sample(range(n), k)
                buckets = {x % b for x in X}          # bucket(x) = x mod b, size n/b each
                cnt = {}
                for u in buckets:
                    g = u % K                          # K | b: groups of b/K buckets
                    cnt[g] = cnt.get(g, 0) + 1
                tot += sum(1 for c in cnt.values() if c >= 2)
            worst = min(worst, tot / trials / k)
    return edges, len(scales), worst
rng = random.Random(396)
print("n b a edges edges/n scales min_mean_lower_bound/k")
for n, b, a in [(2**16, 2**8, 4), (2**20, 2**10, 4), (2**20, 2**14, 16), (2**22, 2**12, 8)]:
    e, J, w = run(n, b, a, 300, rng)
    print(n, b, a, e, round(e / n, 4), J, round(w, 4))
