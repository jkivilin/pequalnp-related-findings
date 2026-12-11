"""Simple closed-form rules against the optimum.  Rule(a, b, T): q = isqrt(n), m = (a q) // b, k = least prime > m,
t = T, g = (k - 1) // T + 1 if T does not divide k - 1 else (k - 1) // T, r = min(n // k, k - g + 1).
Reports the largest n <= NMAX with 3n + 1 <= 4d (the rule's own threshold), and the worst case over ALL integers
k in (m, 2m] (what a proof that only uses Bertrand's postulate can reach)."""
from math import isqrt
from opt import primes, d_of
NMAX = 40000; PR = primes(5000); nxt = {}
import bisect
def nextprime(m): return PR[bisect.bisect_right(PR, m)]
def dk(n, k, T, rmode):
    g = -(-(k - 1) // T); r = n // k
    if rmode: r = max(0, min(r, k - g + 1))
    return d_of(n, k, r, g, T)
for T in (3, 4, 5, 6):
    for a, b in ((1, 1), (5, 4), (3, 2), (2, 1), (5, 2), (3, 1)):
        for rmode in (0, 1):
            bad = 0; badB = 0
            for n in range(2, NMAX + 1):
                m = max(1, (a * isqrt(n)) // b)
                if 4 * dk(n, nextprime(m), T, rmode) >= 3 * n + 1: bad = n
                if n % 7 == 0 or n < 3000:
                    if any(4 * dk(n, k, T, rmode) >= 3 * n + 1 for k in range(m + 1, 2 * m + 1)): badB = n
            print(f'T={T} m={a}/{b} sqrt(n) r={"min" if rmode else "n//k"}: rule threshold {bad + 1}; Bertrand-only threshold about {badB + 1}', flush=True)
