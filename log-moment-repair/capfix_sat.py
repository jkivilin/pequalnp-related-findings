"""Index of the face count on the integer kernel, and an exact certificate, when the moment matrix has torsion.

Method, for each prime p: take a row basis of A (found modulo a large prime); eliminate over Z/p^E with unit pivots;
whenever no unit pivot is left, every remaining row is divisible by p and is divided by p (this saturates the row
lattice at p).  Row operations are recorded, with a power of p per row, so that at the end
      p^k * w  -  mu . A  =  p^k * r      with r = 0 mod p^v    (all modulo p^E),
and v is the p-adic valuation of the index.  The certificate (k, v, mu) is then VERIFIED from scratch in Python
integers:  p^k w - mu.A is divisible by p^(k+v) on every address.  For an integer delta with A delta = 0 this gives
p^k (w.delta) = 0 mod p^(k+v), so w.delta = 0 mod p^v.
That v is not larger is read off the elimination (the residue is not 0 mod p^(v+1)); that half is not certified.
usage: capfix_sat.py"""
import sys, json, numpy as np
from capfix_domain import *
Y = addresses(); N = len(Y); rows = {}
for x, s, z in Y:
    for S in monos(x): rows.setdefault(S, len(rows))
R = len(rows); names = [None] * R
for S, i in rows.items(): names[i] = S
A = np.zeros((R, N), dtype=np.int64)
for j, (x, s, z) in enumerate(Y):
    for S in monos(x): A[rows[S], j] = 1
w = np.array([1 if on_face(*a) else 0 for a in Y], dtype=np.int64)
# a row basis modulo a large prime
P = 32749; M = A % P; basis = []; used = np.zeros(R, dtype=bool)
for c in range(N):
    cand = np.flatnonzero((M[:, c] != 0) & ~used)
    if len(cand) == 0: continue
    r = cand[0]; used[r] = True; basis.append(r)
    M[r] = (M[r] * pow(int(M[r, c]), -1, P)) % P
    nz = np.flatnonzero(M[:, c]); nz = nz[nz != r]
    if len(nz): M[nz] = (M[nz] - np.outer(M[nz, c], M[r])) % P
r0 = len(basis); AB = A[basis]
print(f'L={L} B={B} t={T}: {N} addresses, {R} moments, rank {r0}; face capacity {int(w.sum())}', flush=True)
def saturate(p, E):
    m = p ** E
    M = np.zeros((r0 + 1, N + r0), dtype=np.int64); M[:r0, :N] = AB % m; M[:r0, N:] = np.eye(r0, dtype=np.int64); M[r0, :N] = w % m
    kexp = np.zeros(r0 + 1, dtype=np.int64); used = np.zeros(r0, dtype=bool); loss = 0; npiv = 0
    while True:
        progressed = False
        for c in range(N):
            cand = np.flatnonzero((M[:r0, c] % p != 0) & ~used)
            if len(cand) == 0: continue
            r = cand[0]; used[r] = True; npiv += 1; progressed = True
            inv = pow(int(M[r, c]), -1, m)
            M[r, :N] = (M[r, :N] * inv) % m; M[r, N:] = (M[r, N:] * inv) % m
            nz = np.flatnonzero(M[:, c]); nz = nz[nz != r]
            if len(nz) == 0: continue
            coef = M[nz, c].copy()
            kk = np.maximum(kexp[nz], kexp[r])
            fi = np.array([pow(p, int(v), m) for v in kk - kexp[nz]], dtype=np.int64)
            fr = np.array([pow(p, int(v), m) for v in kk - kexp[r]], dtype=np.int64)
            M[nz, :N] = (M[nz, :N] - np.outer(coef, M[r, :N])) % m
            M[nz, N:] = ((M[nz, N:] * fi[:, None]) % m - (np.outer((coef * fr) % m, M[r, N:]) % m)) % m
            kexp[nz] = kk
        rem = np.flatnonzero(~used)
        rem = rem[(M[rem, :N] != 0).any(axis=1)] if len(rem) else rem
        if len(rem) == 0: break
        assert (M[rem, :N] % p == 0).all()
        M[rem, :N] //= p; kexp[rem] += 1; loss += 1
        assert loss < E - 8, 'precision exhausted'
    res = M[r0, :N]; v = 0
    while v < E - loss - 1 and (res % p ** (v + 1) == 0).all(): v += 1
    return npiv, loss, int(kexp[r0]), v, M[r0, N:].copy()
certs = {}; g = 1
for p, E in ((2, 31), (3, 19), (5, 13), (7, 11), (11, 8), (13, 8)):
    npiv, loss, k, v, track = saturate(p, E)
    print(f'  p = {p}: pivots {npiv}, saturation rounds {loss}, valuation of the face count {v} (certificate uses p^{k})', flush=True)
    assert npiv == r0
    g *= p ** v
    if v > 0:
        mod = p ** (k + v); mu = [(-int(t)) % mod for t in track]      # the recorded row is p^k w + track.A
        # exact verification: p^k w - mu.AB divisible by p^(k+v)
        resid = [(p ** k) * int(x) for x in w]
        for i, cmu in enumerate(mu):
            if cmu:
                S = names[basis[i]]
                for j, (x, s, z) in enumerate(Y):
                    if all(x[q] for q in S): resid[j] -= cmu
        ok = all(t % mod == 0 for t in resid)
        print(f'    certificate for p^{v} = {p ** v}: {p}^{k} w - mu.A divisible by {p}^{k + v} on all {N} addresses: {ok}; mu uses {sum(1 for c in mu if c)} rows', flush=True)
        assert ok
        certs[p] = {'k': k, 'v': v, 'mu': {','.join(map(str, names[basis[i]])): c for i, c in enumerate(mu) if c}}
cap = int(w.sum()); pl = sum(planted(*a) for a in Y if on_face(*a))
print(f'index of the face count on the integer kernel (primes up to 13): g = {g};  F_L*F_(L-1) = {F[L]*F[L-1]}, F_(L-1)^2 = {F[L-1]**2}')
print(f'face capacity {cap}; planted ones on the face {pl}; capacity < g: {cap < g}')
if cap < g and pl == 0: print('=> every 0/1 table with the planted moments is 0 on the whole face.')
json.dump({'L': L, 'B': B, 'T': T, 'g': g, 'capacity': cap, 'rank': r0, 'certs': certs}, open(f'capfix-cert-L{L}-t{T}.json', 'w'))
