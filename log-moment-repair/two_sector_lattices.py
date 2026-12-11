#!/usr/bin/env python3
"""Exact type-level replay of the 10:21Z two-sector post (post-1021Z-two-sector-period.md).  Standard library only.

usage: two_sector_lattices.py [l j t]     (default 13 6 5: the width-32 fixture of the post, k = 1 + 13 + 11 + 7)

A sector has types T = G + {e_1} (G = {0, e_l, v_2..v_l}) and free bits.  For a free support J let sigma_J(z) be the
J-moment of an integer measure in type z.  Rows J + S (S a set of type labels) have degree |J| + |S|, so with
e = t - |J|:  zero moments through degree t-1  <=>  the type moments of sigma_J of degree < e vanish, and the top rows are
the type moments of degree exactly e.  The e_1 type is present only for J legal on the thin sector.
Lambda_J = {degree-e type moments of sigma : sigma integer on the available types, lower type moments zero}."""
import itertools, sys
from fractions import Fraction as Fr
from math import gcd
l, j, t = (int(a) for a in sys.argv[1:4]) if len(sys.argv) > 3 else (13, 6, 5)
F = [0, 1, 1, 1]
for i in range(4, l + 2): F.append(F[i - 1] + F[i - 3])
def e(i): return tuple(1 if q == i else 0 for q in range(1, l + 1))
def add(*vs): return tuple(sum(x) for x in zip(*vs))
G = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)]
T = G + [e(1)]
def rank(rows):
    a = [list(map(Fr, r)) for r in rows]; rk = 0
    for c in range(len(a[0])):
        p = next((q for q in range(rk, len(a)) if a[q][c] != 0), None)
        if p is None: continue
        a[rk], a[p] = a[p], a[rk]; inv = 1 / a[rk][c]; a[rk] = [v * inv for v in a[rk]]
        for q in range(len(a)):
            if q != rk and a[q][c] != 0:
                f = a[q][c]; a[q] = [x - f * y for x, y in zip(a[q], a[rk])]
        rk += 1
    return rk
def det(m):
    a = [list(map(Fr, r)) for r in m]; n = len(a); d = Fr(1)
    for c in range(n):
        p = next((q for q in range(c, n) if a[q][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: a[c], a[p] = a[p], a[c]; d = -d
        d *= a[c][c]
        for q in range(c + 1, n):
            f = a[q][c] / a[c][c]; a[q] = [x - f * y for x, y in zip(a[q], a[c])]
    return d
def moms(types, deg):
    return [[1 if all(z[i] for i in S) else 0 for z in types] for d in range(deg + 1) for S in itertools.combinations(range(l), d)]
print(f'l={l} j={j} t={t}  F_l={F[l]}')
# e >= 3: rigid
assert rank(moms(T, 2)) == len(T)
print('|J| <= t-3: the type moments through degree 2 have full column rank on the l+2 types, so sigma_J = 0 (rigid).  OK')
# e = 2
assert rank(moms(G, 1)) == len(G)
assert rank(moms(T, 1)) == len(T) - 1
print('|J| = t-2: without e_1 the good types are affinely independent, sigma_J = 0 (zero lattice); with e_1 the solutions are '
      'the multiples of one relation rho (rank one).  OK')
# e = 1
D = [[g[i] for i in range(l)] for g in G[1:]]            # differences from type 0
dG = abs(det(D)); assert dG == F[l]
print(f'|J| = t-1: the first moments of zero-sum sigma on the good types form a sublattice of index |det| = {dG} = F_l; '
      'with e_1 it is all of Z^l (e_1, e_2 = v_2 - e_1, e_3 = v_3 - e_2, e_i = v_i - e_(i-1) - e_(i-3)).  OK')
print('|J| = t: no lower constraint, one free unit.  OK')
# the relation and the shared row
A = [[1] * len(T)] + [[z[i] for z in T] for i in range(l)]
# kernel generator by Cramer on the affine basis G
lam_rows = [[g[i] for g in G] for i in range(l)] + [[1] * len(G)]
def solve(rows, rhs):
    n = len(rows); a = [list(map(Fr, r)) + [Fr(b)] for r, b in zip(rows, rhs)]
    for c in range(n):
        p = next(q for q in range(c, n) if a[q][c] != 0)
        a[c], a[p] = a[p], a[c]; inv = 1 / a[c][c]; a[c] = [v * inv for v in a[c]]
        for q in range(n):
            if q != c and a[q][c] != 0:
                f = a[q][c]; a[q] = [x - f * y for x, y in zip(a[q], a[c])]
    return [a[q][n] for q in range(n)]
lam = solve(lam_rows, list(e(1)) + [1])
rho = [int(v * F[l]) for v in lam] + [-F[l]]
gg = 0
for v in rho: gg = gcd(gg, abs(v))
assert gg == 1 and all(sum(r * a for r, a in zip(rho, row)) == 0 for row in A)
pair = lambda p, q: sum(r * z[p - 1] * z[q - 1] for r, z in zip(rho, T))
m0 = abs(pair(l - 4, l - 3)); m1 = abs(pair(j - 1, j))
assert m0 == F[4] == 2 and m1 == F[l - j + 1]
M = m1
print(f'shared row H + pair: modulus {m0} on side 0 (pair of v_(l-3)) and {m1} = F_(l-j+1) on side 1 (pair of v_j).')
if gcd(m0, M) == 1:
    cos = [s for s in range(0, m0 * M) if s % M == (M - 1) % M and s % m0 == 0]
    print(f'  for shared shift M-1 = {M-1} on side 1, the compatible shifts on side 0 are {cos[0]} + {m0*M} Z; '
          f'least |affine parameter| on side 0 = {min(abs(cos[0]), m0*M - cos[0]) // m0}')
    c0 = min(abs(cos[0]), m0 * M - cos[0]) // m0
    npts = 31 ** (t - 2)
    print(f'  lift bound: the e_1 count at H changes by c_0 * F_l = {c0 * F[l]}; with H of {t-2} bits, one per block of six and no other '
          f'blocks, there are 31^{t-2} = {npts} legal e_1 backgrounds with y_H = 1, so sup norm >= {Fr(c0 * F[l], npts)}')
else:
    print('  the moduli are not coprime for this j')
print('domain question: if a = 1 carries a full cube on the shared labels, its top lattice contains every unit '
      '(alternating t-cube), so the split condition (c_0 + Lambda_0) meets (B - c_1 - Lambda_1) for every B and there is no period. '
      'The period needs a = 1 to carry the permuted thin sector, with the shared row selector-free of degree t.')
