#!/usr/bin/env python3
"""Independent check of a witness for card 6be784f8be1c at small k (side project 300). Pure Python.

Usage: python3 -I verify_witness.py K MU FILE
FILE lists cell numbers c = (x >> 1) * (q/2) + (v >> 1); the test S is the union of the cells
{x, x+1} x {v, v+1} (elements of GF(2^k) as integers in the polynomial basis, 1 is the integer 1).
Checks, straight from the definition with h = d = 1 after scaling (mu = h/d):
  (a) S is invariant under x -> x + 1 and v -> v + 1,
  (b) 3 |S| <= q^2,
  (c) for every a in GF(2^k), more than q/2 values x have (x, mu (a^2 + a) x) in S.
"""
import sys
POLY = {5: 0x25, 6: 0x43, 7: 0x89, 8: 0x11D, 9: 0x211, 10: 0x409}
k, mu, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
q = 1 << k; p = POLY[k]
def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1
        if a & q: a ^= p
        b >>= 1
    return r
cells = [int(t) for t in open(fn).read().split()]
assert len(set(cells)) == len(cells)
half = q // 2
S = set()
for c in cells:
    x0, v0 = 2 * (c // half), 2 * (c % half)
    for x in (x0, x0 ^ 1):
        for v in (v0, v0 ^ 1): S.add((x, v))
inv = all((x ^ 1, v) in S and (x, v ^ 1) in S for (x, v) in S)
dens = 3 * len(S) <= q * q
least = q
for a in range(q):
    c = mul(mu, mul(a, a) ^ a)
    least = min(least, sum((x, mul(c, x)) in S for x in range(q)))
print(f"k={k} mu={mu}: {len(cells)} cells, |S|={len(S)}; (a) invariant: {inv}; (b) 3|S| <= q^2: {dens} "
      f"(ratio {len(S) / q / q:.5f}); (c) least line count over all a: {least} > {half}: {least > half}")
