"""Exact minimum of d = (t-1) k + sum_{l<r} (l + g) + 1 + (n - r k) over primes k, r >= 0 with r k <= n, t >= 1,
g >= 0 with k <= t g + 1.  For fixed (k, t) the best g is ceil((k-1)/t) and d is a convex quadratic in r, so the best
r is one of the two integers around k - g + 1/2, clipped to [0, n // k].  Integers only.
usage: opt.py            (table and thresholds)"""
import sys
from math import isqrt
def primes(N):
    s = bytearray([1]) * (N + 1); s[0:2] = b'\0\0'
    for i in range(2, isqrt(N) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(N + 1) if s[i]]
def d_of(n, k, r, g, t): return (t - 1) * k + r * (r - 1) // 2 + r * g + 1 + (n - r * k)
def best(n, PR):
    b = None
    for k in PR:
        if k > n: break
        for t in range(1, k + 1):
            g = -(-(k - 1) // t)
            if (t - 1) * k >= (b[0] if b else n + 1): break
            for r in {max(0, min(n // k, k - g)), max(0, min(n // k, k - g + 1))}:
                d = d_of(n, k, r, g, t)
                if b is None or d < b[0]: b = (d, k, r, g, t)
    return b
if __name__ == '__main__':
    PR = primes(20000)
    N0 = None; lastbad = 0
    for n in range(2, 20001):
        d = best(n, [p for p in PR if p <= 400])[0]
        if 4 * d >= 3 * n + 1: lastbad = n
    print('largest n <= 20000 with 3n + 1 <= 4 d_min(n):', lastbad)
    print('n: d_min (k, r, g, t); 3n+1-4d; d/n; d/n^(4/5)')
    for n in (10, 20, 30, 50, 100, 200, 500, 1000, 2000, 5000, 10**4, 10**5, 10**6):
        d, k, r, g, t = best(n, PR)
        print(f'{n}: {d} ({k}, {r}, {g}, {t}); {3*n+1-4*d}; {d/n:.3f}; {d/n**0.8:.3f}')
