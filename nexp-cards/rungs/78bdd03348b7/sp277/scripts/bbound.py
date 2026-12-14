"""Exact evaluation of the black-box (evaluation-only) bound.

For a deterministic decision tree with q evaluations and a uniformly random A in GL(3n, 2):
  Pr[output = S_A] <= a(k) + b(k)   for every k >= 1, where
  a(k) = C(q,k) * 2^(2nk) / prod_{i<k} (2^(3n) - 2^i)          (k 'fresh' accepted points found)
  b(k) = sum_{j<k} C(q,j) * 2^(6n^2) / |GL(3n,2)|              (fewer found, output still right)
With n advice bits the procedure fails on some A as soon as 2^n * min_k (a(k)+b(k)) < 1.
"""
from fractions import Fraction
from math import comb
import sys


def bound(n, q):
    N = 3 * n
    gl = 1
    for i in range(N):
        gl *= (1 << N) - (1 << i)
    best = None
    pk = 1
    csum = 0  # sum_{j<k} C(q,j)
    for k in range(1, N + 1):
        csum += comb(q, k - 1)
        pk *= (1 << N) - (1 << (k - 1))
        a = Fraction(comb(q, k) * (1 << (2 * n * k)), pk)
        b = Fraction(csum * (1 << (6 * n * n)), gl)
        v = a + b
        if best is None or v < best[0]:
            best = (v, k)
    return best


if __name__ == "__main__":
    import math
    for label, qf in (("q = 2^n", lambda n: 1 << n), ("q = n 2^n / 2", lambda n: n * (1 << n) // 2),
                      ("q = 0.8 n 2^n", lambda n: 8 * n * (1 << n) // 10)):
        ok_from = None
        line = []
        for n in range(1, 41):
            v, k = bound(n, qf(n))
            good = v * (1 << n) < 1
            line.append((n, k, round(math.log2(v) + n, 1)))
            if good and ok_from is None:
                ok_from = n
            if not good:
                ok_from = None
        print(label, ": 2^n * bound < 1 for all n in [", ok_from, ", 40]")
        print("   (n, best k, log2(2^n * bound)):", line[:12], "...", line[-1])
