#!/usr/bin/env python3
"""Small exact checks for project 118.

Part 1: the design from polynomial graphs.  Field F_q, q prime in [h, 2h); points 0..h-1;
set S_p = {(i, p(i)) : i < h} for each polynomial p of degree < a.  Checked exhaustively for
small q: every set has h elements, two different sets share at most a - 1 elements, and there
are q^a sets.  Seed length is h*q.
Part 2: the parameter inequalities of route 1 for sample values: with n = h^3,
S(h) = 2^((log2 h)^2), R = n^c tapes, density 1/n^c, error target 1/(2 n^c):
need S(h) >= 2 * n^(2c) (hardness 1/2 + 1/S against advantage eps/R) and q^a >= R.
Checked in exact integer form for h a power of two; h >= 2^(6c+1) suffices; a = 6c + 1.
Part 3: the mask step: with error 1/(6R) and 2R masks, (1/(6R))^(2R) * 2^R < 1 and the NO
side accepts with probability <= 2R/(6R) = 1/3."""
import itertools
from math import log2
from fractions import Fraction as Fr

def primes_in(lo, hi):
    return [q for q in range(lo, hi) if q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))]

cnt = 0
for h in (2, 3, 4, 5, 6, 7):
    q = primes_in(h, 2 * h)[0]
    for a in (1, 2, 3):
        if q ** a > 400 or a > h: continue      # distinct graphs need a <= h
        sets = []
        for coef in itertools.product(range(q), repeat=a):
            sets.append(frozenset((i, sum(c * i ** e for e, c in enumerate(coef)) % q) for i in range(h)))
        assert len(set(sets)) == q ** a and all(len(s) == h for s in sets)
        assert all(len(s & t) <= a - 1 for s, t in itertools.combinations(sets, 2))
        cnt += 1
print(f"part 1: design checked for {cnt} (h, q, a) triples: sizes h, intersections <= a - 1, q^a sets")

for c in (1, 2, 3, 5, 10):
    a = 6 * c + 1
    # exact integer form with h = 2^e: S(h) = 2^(e^2), n = 2^(3e); need e^2 >= 1 + 6ce and a >= 3c
    first = next(e for e in range(1, 1000) if all(x * x >= 1 + 6 * c * x for x in range(e, 1000)))
    assert first <= 6 * c + 1 and a >= 3 * c
    print(f"part 2: c = {c}: for h = 2^e, S(h) >= 2 n^(2c) holds exactly from e = {first} on "
          f"(h >= 2^(6c+1) suffices); q^a >= n^c with a = {a}")
for R in (1, 2, 5, 10, 100, 1000):
    assert Fr(1, 6 * R) ** (2 * R) * 2 ** R < 1 and Fr(2 * R, 6 * R) == Fr(1, 3)
print("part 3: mask counts ok for sample R")
