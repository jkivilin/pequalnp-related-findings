#!/usr/bin/env python3
"""Type-level exact check of the two-sector candidate (post-1004Z-concrete-candidate.md).  Standard library only.

usage: two_sector_check.py [l j]      (default l=8 j=4)

One sector: types T = G + {e_1} in {0,1}^l (G = {0, e_l, v_2..v_l}), free bits y, H = t-2 free bits.
For an integer measure nu on the sector put sigma(z) = sum_y nu(z,y) y^H.  The rows H and H+{z_i} have degree <= t-1,
so "zero moments through degree t-1" forces  sum sigma = 0  and  sum sigma(z) z = 0.  The rows H+{z_p, z_p'} have degree t.
Everything below is about integer functions on the l+2 types; it applies to every nu, of product form or not.
Two sectors: side-0 labels 1..l; side 1 has its own types 1..l; exactly two labels are shared, the pair {l-3, l-4}
of v_{l-3} on side 0 = the pair {j, j-1} of v_j on side 1; every other type label of one side is a free bit of the other."""
import itertools, sys
from fractions import Fraction as Fr
from math import gcd
l, j = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (8, 4)
assert l >= 8 and 4 <= j <= l - 4
F = [0, 1, 1, 1]
for i in range(4, l + 2): F.append(F[i - 1] + F[i - 3])
def e(i): return tuple(1 if q == i else 0 for q in range(1, l + 1))
def add(*vs): return tuple(sum(x) for x in zip(*vs))
names = ['0', 'e_l', 'v_2', 'v_3'] + [f'v_{i}' for i in range(4, l + 1)] + ['e_1']
T = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)] + [e(1)]

# (0) the integer functions sigma on T with sum sigma = 0 and sum sigma(z) z = 0: exact kernel of an (l+1) x (l+2) matrix
rows = [[1] * (l + 2)] + [[z[i] for z in T] for i in range(l)]
def kernel(rows, n):
    a = [list(map(Fr, r)) for r in rows]; piv = []; rr = 0
    for c in range(n):
        p = next((q for q in range(rr, len(a)) if a[q][c] != 0), None)
        if p is None: continue
        a[rr], a[p] = a[p], a[rr]; inv = 1 / a[rr][c]; a[rr] = [v * inv for v in a[rr]]
        for q in range(len(a)):
            if q != rr and a[q][c] != 0:
                f = a[q][c]; a[q] = [x - f * y for x, y in zip(a[q], a[rr])]
        piv.append(c); rr += 1
    free = [c for c in range(n) if c not in piv]
    out = []
    for fc in free:
        v = [Fr(0)] * n; v[fc] = Fr(1)
        for r_, c in enumerate(piv): v[c] = -a[r_][fc]
        out.append(v)
    return out
ker = kernel(rows, l + 2)
assert len(ker) == 1, 'the relation lattice is not of rank one'
v = ker[0]; den = 1
for x in v: den = den * x.denominator // gcd(den, x.denominator)
rho = [int(x * den) for x in v]; g = 0
for x in rho: g = gcd(g, abs(x))
rho = [x // g for x in rho]
if rho[names.index(f'v_{l}')] < 0: rho = [-x for x in rho]
R = dict(zip(names, rho))
assert R[f'v_{l}'] == 1
for i in range(4, l + 1): assert R[f'v_{i}'] == (-1) ** (l - i) * F[l - i + 1]
assert abs(R['e_1']) == F[l]
print(f'l={l} j={j}  F_l={F[l]}')
print('(0) OK: zero lower moments force sigma = c * rho with one integer c (rank one); rho(v_l)=1, rho(v_i) = (-1)^(l-i) F_(l-i+1) '
      f'for i>=4, |rho(e_1)| = F_l.  rho = {R}')

# pair rows: value of the row H+{p,p'} is c * P[p,p']
P = {}
for p, p2 in itertools.combinations(range(1, l + 1), 2):
    val = sum(r * z[p - 1] * z[p2 - 1] for r, z in zip(rho, T))
    if val: P[(p, p2)] = val
c0 = P[(l - 4, l - 3)]; c1 = P[(j - 1, j)]
assert abs(c0) == F[4] == 2 and abs(c1) == F[l - j + 1]
M = abs(c1)
print(f'(a) shared top row H+pair: side 0 changes it by multiples of {abs(c0)} (= F_4, pair of v_(l-3)), side 1 by multiples of M = F_(l-j+1) = {M}.')
if M % 2 == 1:
    print(f'    Both sides together leave it fixed only if the side-0 parameter c_0 is a multiple of {M} and c_1 a multiple of 2: '
          f'the side-0 contribution is then a multiple of 2M = {2*M}.  OK (M odd).')
else:
    print(f'    M is even: the common period is lcm(2, M) = {2*M//gcd(2,M)}, not 2M.  CLAIM (a) FAILS for this j.')
print('    Assumption used: no other part of the domain can change this row with zero lower moments. In a domain that also contains a '
      'full cube on these coordinates (as the a=1 half of the 09:57Z domain), one alternating t-cube there changes any selector-free '
      'top row by 1; then there is no joint period.  QUESTION for pjscruggs: is the top row meant to carry a selector, or is the half-cube absent here?')

# (b) the other pair rows produced on side 0 when c_0 = M, seen from side 1
shared0 = {l - 4, l - 3}
# side-1 name of a shared label: l-3 -> j, l-4 -> j-1  (the adjacent pair, larger to larger)
to1 = {l - 3: j, l - 4: j - 1}
print(f'(b) side 0 with c_0 = M = {M}: the pair rows it produces, and their cancellation on side 1')
worst = 0
for (p, p2), val in sorted(P.items()):
    if {p, p2} == shared0: continue
    w = M * val; sh = [x for x in (p, p2) if x in shared0]
    if not sh:
        kind = 'pure-free on side 1: one alternating t-cube on a good type, weight w, no extra type needed'; need = 0
    else:
        q1 = to1[sh[0]]
        # tau on side-1 types with sum tau = 0 and first moment w * e_q1 exists (differences of types generate Z^l);
        # without the extra type the differences of G have index F_l, detected by the form sum (-1)^(l-i) F_i z_i:
        r = (w * F[q1]) % F[l]; need = min(r, F[l] - r)
        kind = f'one-type on side 1 (type label {q1}): tau x alternating (t-1)-cube; least |tau(e_1)| = {need}'
    worst = max(worst, need)
    print(f'    row H+{{{p},{p2}}}: value w = {w}; {kind}')
print(f'    Every such row is one-type or pure-free on the other side because exactly two labels are shared.  OK.')
print(f'    The one-type rows are cancelled independently (the correcting measure has zero H-marginal, so it does not move c_1), '
      f'but they need the extra type on side 1: up to |tau(e_1)| = {worst} here, at free pattern y_(H+f) = 1.  '
      'So (b) holds as a lattice statement; it is not free of thin-sector mass.')

# (c) supports
print('(c) structural: a correcting support is H plus at most two free bits; H has at most one bit per block, so a block '
      'receives at most 3 ones. With blocks of six no forbidden all-ones block can occur. OK for block size >= 4 '
      '(for blocks of size 2 or 3 it can fail; not an issue at the real parameters).')

# (d) the lift lower bound
print(f'(d) sigma(e_1) = c * rho(e_1) = -+ c * F_l is the sum of nu over the extra-type points with y_H = 1, so '
      f'max|nu| >= F_l * |c| / #(extra-type points with y_H = 1).  OK (pigeonhole; exact identity checked: |rho(e_1)| = F_l = {F[l]}). '
      f'With the joint period, |Delta c_0| >= M = {M}: bound {F[l]*M} / #points.')
