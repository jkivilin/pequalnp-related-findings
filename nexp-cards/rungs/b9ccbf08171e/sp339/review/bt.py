#!/usr/bin/env python3
# Independent backtracking: count labellings of the six pairs of a 4-set by divisors of n (1 < d < n)
# that are pairwise non-dividing and satisfy the triangle rule f_ac | lcm(f_ab, f_bc).
import sys, itertools
from math import gcd
def divisors(n):
    return [d for d in range(2, n) if n % d == 0]
def lcm(a, b): return a // gcd(a, b) * b
EDGES = list(itertools.combinations(range(4), 2))
TRI = [((0,1),(0,2),(1,2)), ((0,1),(0,3),(1,3)), ((0,2),(0,3),(2,3)), ((1,2),(1,3),(2,3))]
def count(n, stop_at=None):
    D = divisors(n); lab = {}; found = [0]
    def ok():
        for t in TRI:
            if all(e in lab for e in t):
                a, b, c = (lab[e] for e in t)
                if lcm(a, b) % c or lcm(a, c) % b or lcm(b, c) % a: return False
        return True
    def rec(k):
        if stop_at and found[0] >= stop_at: return
        if k == 6: found[0] += 1; return
        e = EDGES[k]
        for d in D:
            if any(d % x == 0 or x % d == 0 for x in lab.values()): continue
            lab[e] = d
            if ok(): rec(k + 1)
            del lab[e]
    rec(0); return found[0]
for n in map(int, sys.argv[1:]):
    print(n, count(n, stop_at=1))
