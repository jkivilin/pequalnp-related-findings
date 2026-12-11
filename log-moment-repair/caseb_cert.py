"""Case B: an integer dual certificate for the period of one top row, and the half-phase test.
Row R = {two type labels of side 0} + {two type labels of side 1}; w = side-0 part of the row.
Certificate: an integer combination mu of the moment rows with  w - mu.A = g v, v integer, on every address.  Then
w.delta is a multiple of g for every integer delta with A delta = 0.  mu is found by elimination over Z/p^e for each
prime power of g with the row operations recorded, combined by the Chinese remainder theorem, and then VERIFIED from
scratch in Python integers (the verification does not trust the elimination).
Half-phase: LP feasibility (HiGHS) of  A y = A b0, 0 <= y <= 1, w.y = w.b0 + g/2  for the planted parity table.
usage: caseb_cert.py a1 a2 b1 b2 g   (labels a1,a2 of side 0, labels b1,b2 of side 1, claimed index g)"""
import sys, json, numpy as np
from caseb_domain import *
a1, a2, b1, b2, g = (int(v) for v in sys.argv[1:6])
Rw = tuple(sorted([TYPE[0][a1 - 1], TYPE[0][a2 - 1], TYPE[1][b1 - 1], TYPE[1][b2 - 1]]))
Y = addresses(); N = len(Y); rows = {}
for x, s, z in Y:
    for S in monos(x): rows.setdefault(S, len(rows))
R = len(rows); names = [None] * R
for S, i in rows.items(): names[i] = S
A = np.zeros((R, N), dtype=np.int32)
for j, (x, s, z) in enumerate(Y):
    for S in monos(x): A[rows[S], j] = 1
w = np.array([1 if (s == 0 and all(x[c] for c in Rw)) else 0 for x, s, z in Y], dtype=np.int64)
def factor(m):
    out = {}; p = 2
    while m > 1:
        while m % p == 0: out[p] = out.get(p, 0) + 1; m //= p
        p += 1
    return out
def solve(p, e):
    m = p ** e; M = np.zeros((R + 1, N + R), dtype=np.int32); M[:R, :N] = A % m; M[:R, N:] = np.eye(R, dtype=np.int32)
    M[R, :N] = w % m; used = np.zeros(R, dtype=bool)
    for c in range(N):
        cand = np.flatnonzero((M[:R, c] % p != 0) & ~used)
        if len(cand) == 0: continue
        r = cand[0]; used[r] = True
        M[r] = (M[r].astype(np.int64) * pow(int(M[r, c]), -1, m)) % m
        nz = np.flatnonzero(M[:, c]); nz = nz[nz != r]
        if len(nz): M[nz] = (M[nz].astype(np.int64) - np.outer(M[nz, c].astype(np.int64), M[r].astype(np.int64))) % m
    assert not M[R, :N].any(), f'w is not in the row space mod {m}'
    return (-M[R, N:].astype(np.int64)) % m
mu = np.zeros(R, dtype=object); mod = 1
for p, e in factor(g).items():
    m = p ** e; part = solve(p, e)
    # CRT: mu = mu (mod mod), = part (mod m)
    inv = pow(mod, -1, m)
    mu = np.array([int(u) + mod * (((int(v) - int(u)) * inv) % m) for u, v in zip(mu, part)], dtype=object); mod *= m
mu = [int(v) % g for v in mu]
# independent verification in Python integers
resid = [int(v) for v in w]
for i, c in enumerate(mu):
    if c:
        S = names[i]
        for j, (x, s, z) in enumerate(Y):
            if all(x[q] for q in S): resid[j] -= c
assert all(v % g == 0 for v in resid), 'certificate fails'
nzmu = {','.join(map(str, names[i])): c for i, c in enumerate(mu) if c}
print(f'L={L}, row {Rw} (side-0 labels {a1},{a2}; side-1 labels {b1},{b2}): certificate OK on {N} addresses: '
      f'w - mu.A = {g} v with v integer; mu uses {len(nzmu)} moment rows with coefficients in 0..{g-1}')
json.dump({'L': L, 'row': Rw, 'g': g, 'mu': nzmu}, open(f'caseb-cert-L{L}-{a1}_{a2}-{b1}_{b2}.json', 'w'))
# half-phase capacity
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
b0 = np.array([sum(x[c] for bl in BLOCKS[s] for c in bl) % 2 for x, s, z in Y])
As = csr_matrix(A.astype(float)); rhs = As @ b0
for shift in (g // 2, g, 1):
    res = linprog(np.zeros(N), A_eq=vstack([As, csr_matrix(w.astype(float))]), b_eq=np.concatenate([rhs, [w @ b0 + shift]]),
                  bounds=(0, 1), method='highs-ipm', options={'time_limit': 600})
    print(f'  planted parity table, side-0 row count {int(w @ b0)} of {int(w.sum())}: shift +{shift}: LP status {res.status} '
          f'({"fractional completion exists" if res.status == 0 else "infeasible" if res.status == 2 else "undetermined"})', flush=True)
