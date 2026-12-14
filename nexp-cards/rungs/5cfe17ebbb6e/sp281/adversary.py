#!/usr/bin/env python3
"""SP281 (python3 -I adversary.py [EPS_EXP]): an explicit finite instance of the hypotheses of `reward`
(card 5cfe17ebbb6e) with small reward: upper bound on the best constant.  Exact rationals.
x-coordinates; eps = 2^-EPS_EXP.  Paths are the leaves of a tree of two-point laws with mean exactly mu_k(x).
Checks: x_k >= -1/32 (k = 8..13), 0 <= x_{k+1} - x_k <= 1, and for every k and every value v of x_k the pooled
drift sum_{i: x_k i = v} w_i (x_{k+1} i - v - mu_k(v)) >= 0 (this is the hypothesis for every l >= 0).
Prints the reward and the number of paths."""
import sys
from fractions import Fraction as Fr
E = int(sys.argv[1]) if len(sys.argv) > 1 else 30
eps = Fr(1, 2 ** E); s = Fr(1, 32)
def mu(k, x): return (k - 2 * (x + s)) / Fr(64 - k)
def law(k, x):
    y = x + s; m = mu(k, x)
    if y >= 1 + s: return [(m, Fr(1))]                   # done region: deterministic mean step
    if y == 0 or y == 1: d1, d2 = s - eps, Fr(1)          # start state or y = 1: just below the next threshold, or 1
    else: d1, d2 = Fr(0), Fr(1)                           # y = s-eps or 1+s-eps: stay, or jump by 1
    p2 = (m - d1) / (d2 - d1); assert 0 <= p2 <= 1
    return [(d1, 1 - p2), (d2, p2)]
paths = [([Fr(-1, 32)], Fr(1))]
for k in range(8, 14):
    new = []
    for xs, w in paths:
        for d, p in law(k, xs[-1]):
            if p > 0: new.append((xs + [xs[-1] + d], w * p))
    paths = new
# checks
assert sum(w for _, w in paths) == 1
for xs, w in paths:
    assert w >= 0
    for k in range(8, 14):
        a, b = xs[k - 8], xs[k - 7]
        assert a >= Fr(-1, 32) and a <= b <= a + 1
for k in range(8, 14):
    pool = {}
    for xs, w in paths:
        v = xs[k - 8]; pool[v] = pool.get(v, 0) + w * (xs[k - 7] - v - mu(k, v))
    assert all(t >= 0 for t in pool.values()), (k, pool)
R = sum(w * ((Fr(3, 7) if xs[5] >= 0 else 0) + (Fr(4, 7) if xs[6] >= 1 else 0)) for xs, w in paths)
print(f"eps = 2^-{E}: {len(paths)} paths, reward = {float(R):.9f}")
print("exact:", R)
