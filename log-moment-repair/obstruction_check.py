#!/usr/bin/env python3
"""Scaled-down exact check of the 09:57Z obstruction (post-0957Z-obstruction.md).

usage: obstruction_check.py l c B t [ilp_seconds]
Analog: selector a; l type bits z; B free blocks of c bits (the post: c = 6); degree t (the post: ceil(log2 k)).
Domain Y: a = 1: everything.  a = 0: types G = {0, e_l, v_2..v_l} with all free assignments, and the extra type
e_1 with the free assignments that have no all-ones block.  H = the first bit of each of the first t-2 blocks.
Steps 1-4 use integers and fractions only.  Step 5 (minimum number of signed addresses) and step 6 (leverage)
use scipy/numpy when present."""
import itertools, sys
from fractions import Fraction as Fr
from math import floor

l, c, B, t = (int(v) for v in sys.argv[1:5]); tl = float(sys.argv[5]) if len(sys.argv) > 5 else 600
assert l >= 4 and c >= 2 and B >= t - 2 >= 1
k = 1 + l + c * B
A_ = 0; Zc = list(range(1, l + 1)); Yc = list(range(l + 1, k))
H = [l + 1 + c * b for b in range(t - 2)]
F = [0, 1, 1, 1]
for i in range(4, l + 1): F.append(F[i - 1] + F[i - 3])
Fl = F[l]; M = Fl // 2
def e(i): return tuple(1 if j == i else 0 for j in range(1, l + 1))
def add(*vs): return tuple(sum(x) for x in zip(*vs))
G = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)]
assert len(set(G)) == l + 1 and all(set(v) <= {0, 1} for v in G)
frees = list(itertools.product((0, 1), repeat=c * B))
thin_ok = lambda y: all(sum(y[c * b:c * b + c]) < c for b in range(B))
Y = [(1,) + z + y for z in itertools.product((0, 1), repeat=l) for y in frees]
Y += [(0,) + z + y for z in G for y in frees]
Y += [(0,) + e(1) + y for y in frees if thin_ok(y)]
Yset = set(Y)
print(f'analog: l={l} c={c} B={B} t={t}  k={k}  |Y|={len(Y)} (>= 2^(k-1) = {2**(k-1)})  F_l={Fl}  M={M}  H={H}')

# ---- step 1: the score
def q(x):
    a, z, y = x[0], x[1:l + 1], x[l + 1:]
    if a == 1 or any(x[h] == 0 for h in H): return Fr(0)
    return sum(Fr((-1) ** (l - i) * F[i], Fl) * z[i - 1] for i in range(1, l + 1))
nonint = {}
for x in Y:
    v = q(x)
    if v.denominator != 1: nonint[x] = v
assert all(x[0] == 0 and x[1:l + 1] == e(1) and all(x[h] for h in H) for x in nonint)
assert set(nonint.values()) <= {Fr(1, Fl), Fr(-1, Fl)} and len(nonint) > 0
thin_H = [x for x in Y if x[0] == 0 and x[1:l + 1] == e(1) and all(x[h] for h in H)]
assert len(thin_H) == len(nonint)
print(f'step 1 OK: q = (1-a) y_H L(z) has degree {1 + len(H) + 1} = t, is integral on Y except at the {len(nonint)} addresses '
      f'(a=0, z=e_1, y_H=1), where it is {sorted(set(nonint.values()))[0]}; sum of squared distances = {Fr(len(nonint), Fl * Fl)}')

# ---- step 2: mu(z), affine in z; mu(e_1) = sum lambda_z mu(z)
def column(x):
    ones = [i for i in range(k) if x[i]]
    return {S: 1 for i in range(t + 1) for S in itertools.combinations(ones, i)}
def corners(z):
    """(address, sign) over the H-cube and the selector, + at a=0, y_H=1, free bits outside H zero"""
    out = []
    for a in (0, 1):
        for bits in itertools.product((0, 1), repeat=len(H)):
            x = [0] * k; x[0] = a
            for i in range(l): x[1 + i] = z[i]
            for h, v in zip(H, bits): x[h] = v
            out.append((tuple(x), (-1) ** a * (-1) ** (len(H) - sum(bits))))
    return out
def mu(z):
    acc = {}
    for x, s in corners(z):
        for S in column(x): acc[S] = acc.get(S, 0) + s
    return {S: v for S, v in acc.items() if v != 0}
for z in G + [e(1)]:
    assert all(x in Yset for x, _ in corners(z)), 'a corner is outside the domain'
    m = mu(z)
    # only rows containing a and all of H survive, and they are 1 or z_i (up to one sign)
    assert all(A_ in S and set(H) <= set(S) for S in m)
    base = tuple(sorted([A_] + H)); sg = m[base]
    assert abs(sg) == 1
    for S, v in m.items():
        extra = [i for i in S if i not in base]
        assert len(extra) <= 1 and (not extra or (extra[0] in Zc and z[extra[0] - 1] == 1)) and v == sg
    assert len(m) == 1 + sum(z)
# affine coordinates of e_1 in G (exact)
def solve(rows, rhs):
    n = len(rows); a = [list(map(Fr, r)) + [Fr(b)] for r, b in zip(rows, rhs)]
    for col in range(n):
        p = next(r for r in range(col, n) if a[r][col] != 0)
        a[col], a[p] = a[p], a[col]
        inv = 1 / a[col][col]; a[col] = [v * inv for v in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                f = a[r][col]; a[r] = [v - f * w for v, w in zip(a[r], a[col])]
    return [a[r][n] for r in range(n)]
rows = [[g[i] for g in G] for i in range(l)] + [[1] * (l + 1)]
lam = solve(rows, list(e(1)) + [1])          # also proves that G is an affine basis (the system is nonsingular)
assert all((v * Fl).denominator == 1 for v in lam)
mu1 = mu(e(1)); comb_ = {}
for g, lz in zip(G, lam):
    for S, v in mu(g).items(): comb_[S] = comb_.get(S, 0) + lz * v
assert {S: v for S, v in comb_.items() if v != 0} == {S: Fr(v) for S, v in mu1.items()}
print(f'step 2 OK: mu(z) has only the rows {{a}}+H and {{a}}+H+{{z_i}} (affine in z); G is an affine basis; '
      f'mu(e_1) = sum lambda_z mu(z) with F_l*lambda integral; lambda = {[str(v) for v in lam]}')

# ---- step 3: the remainder d
good = []; coef = {}
for g, lz in zip(G, lam):
    for x, s in corners(g):
        coef[x] = coef.get(x, 0) + M * lz * s
        if x not in good: good.append(x)
d = {S: Fr(M * v) for S, v in mu1.items()}
for x in good:
    fl = floor(coef[x])
    for S in column(x): d[S] = d.get(S, 0) - fl
d = {S: v for S, v in d.items() if v != 0}
assert all(v.denominator == 1 for v in d.values())
frac = {x: coef[x] - floor(coef[x]) for x in good}
chk = {}
for x in good:
    for S in column(x): chk[S] = chk.get(S, 0) + frac[x]
assert {S: v for S, v in chk.items() if v != 0} == d and all(0 <= v < 1 for v in frac.values())
# independence of the good-corner columns: exact elimination on their columns
allS = sorted({S for x in good for S in column(x)})
mat = [[Fr(1) if S in column(x) else Fr(0) for x in good] for S in allS]
rk = 0
for col in range(len(good)):
    p = next((r for r in range(rk, len(mat)) if mat[r][col] != 0), None)
    if p is None: continue
    mat[rk], mat[p] = mat[p], mat[rk]
    inv = 1 / mat[rk][col]; mat[rk] = [v * inv for v in mat[rk]]
    for r in range(len(mat)):
        if r != rk and mat[r][col] != 0:
            f = mat[r][col]; mat[r] = [v - f * w for v, w in zip(mat[r], mat[rk])]
    rk += 1
assert rk == len(good)
print(f'step 3 OK: d = M mu(e_1) - floors is an integer vector, an integer combination of columns of Y, and equals '
      f'sum frac_x A_x over the {len(good)} good-corner columns with all frac_x in [0,1); these columns are independent')

# ---- step 4: the score of d
qcoef = {}
for i in range(1, l + 1):
    ci = Fr((-1) ** (l - i) * F[i], Fl)
    qcoef[tuple(sorted(H + [i]))] = ci
    qcoef[tuple(sorted([A_] + H + [i]))] = -ci
for x in Y[::max(1, len(Y) // 500)]:
    assert sum(v for S, v in qcoef.items() if all(x[i] for i in S)) == q(x)     # q as a functional on columns
qd = sum(qcoef.get(S, 0) * v for S, v in d.items())
dist = min(qd - floor(qd), floor(qd) + 1 - qd)
assert dist == Fr(M, Fl)
print(f'step 4 OK: q(d) = {qd}, distance to the integers = {dist} = M/F_l.  Every address scores an integer or +-1/F_l, '
      f'so any signed sum of s addresses equal to d has s >= M = {M} (either sign).')

# ---- steps 5, 6
try:
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import csr_matrix
except Exception as ex:
    print('steps 5, 6 skipped (no numpy/scipy):', ex); sys.exit(0)
Srows = [S for i in range(t + 1) for S in itertools.combinations(range(k), i)]
idx = {S: i for i, S in enumerate(Srows)}
r_i = []; c_i = []
for j, x in enumerate(Y):
    for S in column(x): r_i.append(idx[S]); c_i.append(j)
n = len(Y)
Am = csr_matrix((np.ones(len(r_i)), (r_i, c_i)), shape=(len(Srows), n))
dv = np.zeros(len(Srows))
for S, v in d.items(): dv[idx[S]] = int(v)
import time
t0 = time.time()
res = milp(np.ones(2 * n), constraints=LinearConstraint(csr_matrix(np.hstack([Am.toarray(), -Am.toarray()])), dv, dv),
           integrality=np.ones(2 * n), bounds=Bounds(0, 1), options={'time_limit': tl})
if res.x is None:
    print(f'step 5: no solution within {tl:.0f}s (status {res.status})')
else:
    val = int(round(res.fun)); x = np.round(res.x).astype(int); delta = x[:n] - x[n:]
    assert (Am @ delta == dv).all()
    nthin = sum(1 for j in range(n) if delta[j] != 0 and Y[j] in nonint)
    print(f'step 5: minimum number of signed addresses (either sign, each address once) = {val} '
          f'({"proved optimal" if res.status == 0 else "best found, not proved"}, {time.time()-t0:.0f}s); bound M = {M}; '
          f'the solution uses {nthin} of the non-integral thin addresses')
# leverage of the columns (float): a_x^T (A A^T)^+ a_x
Ad = Am.toarray(); Ad = Ad[np.abs(Ad).sum(axis=1) > 0]
Gm = Ad @ Ad.T
Pinv = np.linalg.pinv(Gm, hermitian=True)
lev = np.einsum('ij,ij->j', Ad, Pinv @ Ad)
print(f'step 6 (float): rank {np.linalg.matrix_rank(Gm)}, leverage max {lev.max():.4f} (2^(-k/2) = {2**(-k/2):.4f}), '
      f'max on the thin non-integral addresses {max(lev[j] for j in range(n) if Y[j] in nonint):.4f}; lattice stability not computed')
