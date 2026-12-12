#!/usr/bin/env python3
"""Project 190: a small-case sanity test of the Lean statement `light_points_quarter` (not a proof).
For supports W of polynomials of degree <= R - h (and XORs of flats, and coordinate flats), every
coordinate set I, and all k, j for which the hypotheses hold:
  |W| <= 2^k,  2^(k+2+2j) <= 2^h |T|   ==>   4 #{x in T : |x| <= j} <= 3 |T|.
Also checks the parity form of the degree hypothesis used in the Lean file: for every S with |S| < h the
number of points of W containing S is even."""
import random
from math import ceil, log2
random.seed(190)
par = lambda x: bin(x).count("1") & 1
def anf(table, v):
    a = list(table)
    for i in range(v):
        for x in range(1 << v):
            if (x >> i) & 1: a[x] ^= a[x ^ (1 << i)]
    return a
cases = 0; nonvac = 0; tight = 0; parity = 0
for trial in range(60):
    R = random.choice((8, 9, 10)); h = random.randint(2, 6); kind = trial % 3
    if kind == 0:
        co = [1 if (bin(m).count("1") <= R - h and random.random() < random.choice((0.02, 0.2))) else 0 for m in range(1 << R)]; tab = anf(co, R)
    elif kind == 1:
        tab = [0] * (1 << R)
        for _ in range(random.randint(1, 4)):
            forms = []
            while len(forms) < R - h:
                l = random.getrandbits(R)
                if l and l not in forms: forms.append(l)
            rhs = [random.randrange(2) for _ in forms]
            for x in range(1 << R):
                if all(par(l & x) == b for l, b in zip(forms, rhs)): tab[x] ^= 1
    else:
        keep = random.sample(range(R), h); km = sum(1 << i for i in keep); tab = [1 if x & ~km == 0 else 0 for x in range(1 << R)]
    W = [x for x in range(1 << R) if tab[x]]
    if not W: continue
    for S in range(1 << R):                                     # the parity hypothesis of the Lean statement
        if bin(S).count("1") < h:
            assert sum(1 for x in W if x & S == S) % 2 == 0; parity += 1
    k = max(0, ceil(log2(len(W))))
    for I in range(1 << R):
        T = [x for x in W if x & ~I == 0]
        if not T: continue
        for kk in (k, k + 1):
            for j in range(0, R):
                cases += 1
                if 2 ** (kk + 2 + 2 * j) <= 2 ** h * len(T):
                    light = sum(1 for x in T if bin(x).count("1") <= j)
                    assert 4 * light <= 3 * len(T); nonvac += 1; tight = max(tight, light / len(T))
print(f"{parity} parity checks of the degree hypothesis; {cases} (W, I, k, j) cases, {nonvac} with the hypotheses satisfied: the conclusion holds in all; largest light fraction seen {tight:.3f} (bound 0.75)")
