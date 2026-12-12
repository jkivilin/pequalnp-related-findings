#!/usr/bin/env python3
"""Project 192 (post 20346877): exact small check of the inner code and the concatenation.

N1  The arithmetic: Hoeffding for m = 2^24 b signs and deviation 1/1024 gives 2 exp(-8b) per character,
    and 2 q exp(-8b) < 1 for every b >= 1.
N2  The derandomisation at scaled size (q = 16, bias bound 1/4, m = 112): conditional expectations of
    the number of violating characters, computed with exact binomial tails, never increase; the final
    list has no violation.
N3  The concatenation at scaled size: for every nonzero polynomial of degree < 3 over GF(16), the mean
    of (-1)^Tr(v_j P(u)) over all (u, j) is at most (d - 1)/q + (inner bound) in absolute value."""
import itertools, sys
from fractions import Fraction as Fr
from math import comb, exp, log
sys.path.insert(0, ".")
from lemma_core import GF

print("N1")
for b in (1, 2, 8, 20, 64):
    per = 2 * exp(-(2 ** 24 * b) * (2.0 ** -10) ** 2 / 2); tot = 2 * 2.0 ** b * exp(-8 * b); assert abs(log(per / 2) + 8 * b) < 1e-9 and tot < 1
print("  m eps^2 / 2 = 2^24 b * 2^-20 / 2 = 8b, so each nonzero a fails with probability <= 2 exp(-8b); expected violations < 2 q exp(-8b) = 2 (2/e^8)^b < 1 (checked for b = 1, 2, 8, 20, 64)")

print("N2")
b = 4; F = GF(b); q = 16; m = 112; thr = m // 4                 # violation: |sign sum| > m/4
tr = []
for x in range(q):
    acc = 0; y = x
    for _ in range(b): acc ^= y; y = F.mul(y, y)
    tr.append(acc & 1)
sgn = [[1 - 2 * tr[F.mul(a, v)] for v in range(q)] for a in range(q)]
tail_cache = {}
def tail(rem, s):
    """probability that |s + (sum of rem uniform signs)| > thr, as an integer numerator over 2^rem"""
    key = (rem, s)
    if key not in tail_cache:
        tail_cache[key] = sum(comb(rem, k) for k in range(rem + 1) if abs(s + 2 * k - rem) > thr)
    return tail_cache[key]
sums = [0] * q; lst = []; prev = Fr(sum(tail(m, 0) for a in range(1, q)), 2 ** m); start = prev; assert prev < 1
for i in range(m):
    rem = m - i - 1; best = None
    for v in range(q):
        val = sum(tail(rem, sums[a] + sgn[a][v]) for a in range(1, q))
        if best is None or val < best[0]: best = (val, v)
    cur = Fr(best[0], 2 ** rem); assert cur <= prev; prev = cur
    lst.append(best[1])
    for a in range(1, q): sums[a] += sgn[a][best[1]]
assert prev == 0 and all(abs(sums[a]) <= thr for a in range(1, q))
print(f"  q = 16, m = {m}, bound 1/4: expected violations start at {float(start):.4f} < 1, never increase along the greedy choices, and end at 0; largest |mean| of the final list {max(abs(s) for s in sums[1:])}/{m}")

print("N3")
d = 3; worst = Fr(0)
for P in itertools.product(range(q), repeat=d):
    if not any(P): continue
    tot = 0
    for u in range(q):
        acc = 0
        for c in reversed(P): acc = F.mul(acc, u) ^ c
        tot += sums[acc] if acc else m
    worst = max(worst, abs(Fr(tot, q * m)))
bound = Fr(d - 1, q) + Fr(1, 4); assert worst <= bound
print(f"  all {q ** d - 1} nonzero polynomials of degree < {d}: largest |mean| over the {q * m} columns is {float(worst):.4f} <= (d-1)/q + 1/4 = {float(bound):.4f}; any subset of coefficient bits (a row prefix) is covered, being a subset of these combinations")
print(f"  real sizes: rows = b * floor(q/1024), columns N = 2^24 q b, so rows/N -> 2^-34; bound 1/1024 + 1/1024 = 1/512")
