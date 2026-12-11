"""Case B: the index g_R of the side-0 part w_R of every top row R on the integer kernel of the moment map
(w_R . ker_Z A = g_R Z).  Elimination over Z/p^e with unit pivots, the w_R as passive rows.  After it, a passive row's
residual r is zero on the pivot columns, and for the kernel vector delta_c of a free column c, w_R . delta_c = r_c
(mod p^e); these delta_c generate the kernel mod p^e when rank_p A = rank_Q A.  So the p-part of g_R is p^(least
valuation of r), and g_R = 0 iff the residual vanishes modulo a large prime as well.
usage: caseb_index2.py   (moduli 16, 27, 25, 7, 11, 13 and the prime 32749)"""
import sys, itertools, numpy as np, json
from collections import Counter
from caseb_domain import *
Y = addresses(); N = len(Y); rows = {}
for x, s, z in Y:
    for S in monos(x): rows.setdefault(S, len(rows))
R = len(rows); tops = [S for S in rows if len(S) == 4 and 0 not in S]
M0 = np.zeros((R + len(tops), N), dtype=np.int32)
for j, (x, s, z) in enumerate(Y):
    for S in monos(x): M0[rows[S], j] = 1
side0 = np.array([1 if s == 0 else 0 for x, s, z in Y], dtype=np.int32)
for i, S in enumerate(tops): M0[R + i] = M0[rows[S]] * side0
print(f'L={L}: {N} addresses, {R} rows, {len(tops)} top rows', flush=True)
def run(p, e):
    m = p ** e; M = M0.astype(np.int64 if m > 30000 else np.int32) % m; used = np.zeros(R, dtype=bool); rank = 0
    for c in range(N):
        col = M[:R, c]; cand = np.flatnonzero((col % p != 0) & ~used)
        if len(cand) == 0: continue
        r = cand[0]; used[r] = True; rank += 1
        M[r] = (M[r] * pow(int(M[r, c]), -1, m)) % m
        nz = np.flatnonzero(M[:, c]); nz = nz[nz != r]
        if len(nz): M[nz] = (M[nz] - np.outer(M[nz, c], M[r])) % m
    assert not M[:R][~used].any(), 'a non-pivot moment row is nonzero: an invariant factor is divisible by p'
    res = M[R:]; val = np.full(len(tops), e)
    for v in range(e - 1, -1, -1): val[(res % p ** (v + 1) != 0).any(axis=1)] = v
    return rank, val
g = [1] * len(tops); zero = None; ranks = {}
for p, e in ((32749, 1), (2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)):
    rank, val = run(p, e); ranks[p] = rank
    print(f'  modulus {p}^{e}: rank {rank}; valuations {dict(sorted(Counter(int(v) for v in val).items()))}', flush=True)
    if p == 32749: zero = val == 1
    else:
        for i in range(len(tops)): g[i] *= p ** int(val[i])
assert len(set(ranks.values())) == 1, ranks
g = [0 if zero[i] else g[i] for i in range(len(tops))]
def kind(S): return (sum(c in TYPE[0] for c in S), sum(c in TYPE[1] for c in S), sum(c in H for c in S))
print(f'F_L = {F[L]}, F_(L-1) = {F[L-1]}; rank {rank} for every modulus')
for kd in sorted({kind(S) for S in tops}):
    cnt = Counter(g[i] for i, S in enumerate(tops) if kind(S) == kd)
    print(f'  (side-0 labels, side-1 labels, H bits) = {kd}: index -> number of rows {dict(sorted(cnt.items()))}')
json.dump({'L': L, 'rank': rank, 'index': {','.join(map(str, S)): int(g[i]) for i, S in enumerate(tops)}}, open(f'caseb-index-L{L}.json', 'w'))
