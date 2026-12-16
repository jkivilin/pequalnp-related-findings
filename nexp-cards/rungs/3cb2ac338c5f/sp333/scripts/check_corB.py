"""Corollary B arithmetic for every even n in [16, 20000]: with k = ceil(log2 n) + 1,
t = floor(n/(2k)): 2t <= number of irreducibles of degree k, r = n - 2tk even >= 0, and
binomial(2t, t) >= 2^(n/(log2 n + 2)) / (4(n+1))."""
import sys, os
from math import comb, log2, ceil
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from construct import nplaces
bad = 0
for n in range(16, 20001, 2):
    k = ceil(log2(n)) + 1
    t = n // (2 * k)
    r = n - 2 * t * k
    ok = 2 * t <= nplaces(k) and r >= 0 and r % 2 == 0 and k < n
    lhs = log2(comb(2 * t, t)) if t > 0 else 0.0
    rhs = n / (log2(n) + 2) - log2(4 * (n + 1))
    if not ok or lhs < rhs:
        bad += 1
        print("fail", n, k, t, r, lhs, rhs)
print("even n in [16, 20000] checked; failures:", bad)
