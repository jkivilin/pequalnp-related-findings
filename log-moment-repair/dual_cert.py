#!/usr/bin/env python3
"""Exact dual certificate for the empty Boolean fibres of case (A) (two_sector_domain.py).  Standard library only.

w = indicator of the side-0 addresses on the shared top row {4,5,15,16}.  The script builds a rational combination mu of
the moment rows (degree <= 4) such that  w - mu.A  is 6 times an integer vector on all 5058 addresses.  Consequence:
for two Boolean (or integer) tables with the same moments of degree <= 4, delta = difference satisfies A delta = 0, so
w.delta = 6 (v.delta) is a multiple of 6: the side-0 part of the shared row can only move by multiples of 6.

Construction.  On the types T = G + {e_1} of a sector the only integer relation with zero sum and zero first moment
is rho (rho(v_8) = 1, rho(v_5) = -2, rho(v_4) = 3).  Hence e_{v_5} + 2 e_{v_8} and e_{v_4} - 3 e_{v_8} are restrictions
of affine functions alpha, alpha' of the type bits.  mu_a = the polynomial (1-a) y_15 y_16 alpha(z) (side-0 type bits z):
w - mu_a.A = -2 [side 0, type v_8, y_H = 1].  mu_b = the row {4,5,15,16} minus a y_15 y_16 alpha'(z') (side-1 type bits z'):
w - mu_b.A = -3 [side 1, type v_8, y_H = 1].  mu = 3 mu_a - 2 mu_b."""
import json
from fractions import Fraction as Fr
from two_sector_domain import *

def affine_on_types(values):
    """coefficients (c0, c1..c8) of the affine function of the type bits with the given values on G + [E1]"""
    pts = G + [E1]
    rows = [[1] + list(z) for z in pts[:9]]
    n = 9; a = [list(map(Fr, r)) + [Fr(values[i])] for i, r in enumerate(rows)]
    for c in range(n):
        p = next(q for q in range(c, n) if a[q][c] != 0)
        a[c], a[p] = a[p], a[c]; inv = 1 / a[c][c]; a[c] = [v * inv for v in a[c]]
        for q in range(n):
            if q != c and a[q][c] != 0:
                f = a[q][c]; a[q] = [x - f * y for x, y in zip(a[q], a[c])]
    co = [a[q][n] for q in range(n)]
    assert all(co[0] + sum(co[i + 1] * z[i] for i in range(8)) == values[j] for j, z in enumerate(pts)), 'not affine'
    return co
names = ['0', 'e_8', 'v_2', 'v_3', 'v_4', 'v_5', 'v_6', 'v_7', 'v_8', 'e_1']
val_a = [0] * 10; val_a[names.index('v_5')] = 1; val_a[names.index('v_8')] = 2
val_b = [0] * 10; val_b[names.index('v_4')] = 1; val_b[names.index('v_8')] = -3
al = affine_on_types(val_a); alp = affine_on_types(val_b)
mu = {}
def addmono(S, c):
    S = tuple(sorted(S)); mu[S] = mu.get(S, 0) + c
# 3 * mu_a : (1 - a) y15 y16 (al0 + sum al_i z_i), z_i at side-0 type coordinates
for i, c in enumerate(al):
    extra = [] if i == 0 else [TYPE[0][i - 1]]
    addmono(H + extra, 3 * c); addmono([0] + H + extra, -3 * c)
# -2 * mu_b : -2 * ( row {4,5,15,16}  -  a y15 y16 (alp0 + sum alp_i z'_i) )
addmono(list(SHARED) + H, Fr(-2))
for i, c in enumerate(alp):
    extra = [] if i == 0 else [TYPE[1][i - 1]]
    addmono([0] + H + extra, 2 * c)
mu = {S: c for S, c in mu.items() if c != 0}
assert all(len(S) <= T for S in mu)
Y = addresses(); SH = set(H) | set(SHARED)
worst = set()
for x, side, z in Y:
    w = 1 if (side == 0 and all(x[c] for c in SH)) else 0
    val = sum((c for S, c in mu.items() if all(x[i] for i in S)), Fr(0))
    r = Fr(w - val) / 6
    assert r.denominator == 1, (x, r)
    worst.add(int(r))
print(f'certificate OK on {len(Y)} addresses: w - mu.A = 6 v with v integer (values of v: {sorted(worst)}); '
      f'mu has {len(mu)} monomials of degree <= {max(len(S) for S in mu)}, denominators {sorted({c.denominator for c in mu.values()})}')
print('hence the side-0 part of the shared row differs by a multiple of 6 between any two integer tables with equal moments; '
      'shifts +2, -2, +4, -4 have empty Boolean fibres.')
json.dump({'rows': [[list(S), str(c)] for S, c in sorted(mu.items())]}, open('dual_cert_caseA.json', 'w'))
