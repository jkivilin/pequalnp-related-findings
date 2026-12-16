#!/usr/bin/env python3
"""Smallest n with six pairwise non-dividing divisors other than 1 and n (step 2 alone, no triangle rule);
also confirms there is none for n = 2pq up to 2000.  Usage: python3 -I antichain.py NMAX"""
import sys
from itertools import combinations


def has_antichain6(n):
    ds = [d for d in range(2, n) if n % d == 0]
    # greedy-free exact search: backtracking
    def rec(start, chosen):
        if len(chosen) == 6:
            return True
        for t in range(start, len(ds)):
            d = ds[t]
            if all(d % c and c % d for c in chosen):
                if rec(t + 1, chosen + [d]):
                    return True
        return False
    return rec(0, [])


def is_2pq(n):
    if n % 2:
        return False
    m = n // 2
    for p in range(3, int(m ** 0.5) + 1, 2):
        if m % p == 0:
            q = m // p
            return q != p and q % 2 == 1 and all(q % r for r in range(2, int(q ** 0.5) + 1)) and all(p % r for r in range(2, int(p ** 0.5) + 1))
    return False


N = int(sys.argv[1])
first = [n for n in range(2, N + 1) if has_antichain6(n)]
print("n <=", N, "with six pairwise non-dividing proper divisors (>1):", len(first), "smallest:", first[:12])
print("any 2pq among them:", [n for n in first if is_2pq(n)])
