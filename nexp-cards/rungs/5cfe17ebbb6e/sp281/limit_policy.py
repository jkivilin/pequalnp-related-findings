#!/usr/bin/env python3
"""SP281: value of the limit adversary for `reward` (y = x + 1/32 coordinates, s = 1/32), exact rationals, eps -> 0.
States: Z (y=0, start), B (y = s-), O (y = 1), T (y = 1+s-), DONE (y >= 1+s).
Laws (two-point, mean exactly mu_k(y) in the limit):
  Z: d in {s-, 1}  -> B or O;   B: d in {0, 1} -> B or T;   O: d in {s-, 1} -> T or DONE(2 >= 1+s);
  T: d in {0, 1} -> T or DONE.
Reward (3/7)[y13 >= s] + (4/7)[y14 >= 1+s]."""
from fractions import Fraction as Fr
s = Fr(1, 32)
def mu(k, y): return (k - 2 * y) / Fr(64 - k)
Y = {'Z': Fr(0), 'B': s, 'O': Fr(1), 'T': 1 + s}
def law(k, st):
    m = mu(k, Y[st])
    if st in ('Z', 'O'):
        p = (m - s) / (1 - s)          # prob of d = 1; else d = s-
        return {('B' if st == 'Z' else 'T'): 1 - p, ('O' if st == 'Z' else 'DONE'): p}
    return {st: 1 - m, ('T' if st == 'B' else 'DONE'): m}
dist = {'Z': Fr(1)}
for k in range(8, 13):
    nd = {}
    for st, p in dist.items():
        if st == 'DONE': nd['DONE'] = nd.get('DONE', 0) + p; continue
        for t, q in law(k, st).items(): nd[t] = nd.get(t, 0) + p * q
    dist = nd
# stage 13 -> 14
val = Fr(0)
for st, p in dist.items():
    if st == 'DONE': val += p; continue
    if st == 'B': continue
    lw = law(13, st)
    val += p * (Fr(3, 7) + Fr(4, 7) * lw.get('DONE', 0))
print("distribution at stage 13:", {k: float(v) for k, v in dist.items()})
print("limit policy value:", val, float(val))
