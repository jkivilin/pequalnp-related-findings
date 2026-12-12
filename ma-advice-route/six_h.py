#!/usr/bin/env python3
"""Project 228 (post 20351640): the (6H - 10) r argument built explicitly over GF(10007), and the rank of R on W at H = 4.

For r x r matrix polynomials M on l bits of degree <= l - H, M(0) = I (random, and the constant M = I when l = H):
 S1  dim W >= H r s for W = sum_i im(P_i V) (with the auxiliary tensor factor of dimension s = 2^l).
 S2  R = stack of U T^-1 and all U P_j T^-1: rank on W, rank of the lower rows alone on W; R T^q W = 0 for 1 <= q <= 2H - 6
     (and the first q where it fails).
 S3  dim K_m for m = 0..2H - 6 and the increments (claimed >= 2 r s each).
 S4  The stack of U and all U P_j annihilates K_(2H-6) and has rank >= (H + 1) r s; N' = sum_(z != 0) rank >= (6H - 11) r."""
import itertools, random
import numpy as np
random.seed(228); np.random.seed(228)
P = 10007

def rank_mod(A):
    A = np.array(A, dtype=np.int64) % P
    if A.size == 0: return 0
    n, m = A.shape; rk = 0
    for c in range(m):
        nz = np.nonzero(A[rk:, c])[0]
        if len(nz) == 0: continue
        pr = rk + nz[0]
        if pr != rk: A[[rk, pr]] = A[[pr, rk]]
        A[rk] = (A[rk] * pow(int(A[rk, c]), P - 2, P)) % P
        o = np.nonzero(A[:, c])[0]; o = o[o != rk]
        if len(o): A[o] = (A[o] - np.outer(A[o, c], A[rk])) % P
        rk += 1
        if rk == n: break
    return rk
def col_basis(A):
    """Columns of A forming a basis of its column space (as a matrix)."""
    R = np.array(A, dtype=np.int64).T % P; n, m = R.shape; rk = 0; keep = []
    work = R.copy(); idx = list(range(n))
    for c in range(m):
        nz = np.nonzero(work[rk:, c])[0]
        if len(nz) == 0: continue
        pr = rk + nz[0]
        if pr != rk: work[[rk, pr]] = work[[pr, rk]]; idx[rk], idx[pr] = idx[pr], idx[rk]
        work[rk] = (work[rk] * pow(int(work[rk, c]), P - 2, P)) % P
        o = np.nonzero(work[rk + 1:, c])[0] + rk + 1
        if len(o): work[o] = (work[o] - np.outer(work[o, c], work[rk])) % P
        rk += 1
        if rk == n: break
    return np.array(A, dtype=np.int64)[:, sorted(idx[:rk])] % P
def rank_factor(Mz):
    A = np.array(Mz, dtype=np.int64) % P; r = A.shape[0]; cols = []
    for c in range(r):
        if rank_mod(A[:, cols + [c]]) > len(cols): cols.append(c)
    if not cols: return np.zeros((r, 0), dtype=np.int64), np.zeros((0, r), dtype=np.int64)
    Um = A[:, cols]; k = len(cols); aug = np.concatenate([Um, A], axis=1) % P; rk = 0
    for c in range(k):
        nz = np.nonzero(aug[rk:, c])[0]; pr = rk + nz[0]; aug[[rk, pr]] = aug[[pr, rk]]; aug[rk] = (aug[rk] * pow(int(aug[rk, c]), P - 2, P)) % P
        o = np.nonzero(aug[:, c])[0]; o = o[o != rk]; aug[o] = (aug[o] - np.outer(aug[o, c], aug[rk])) % P; rk += 1
    V = aug[:k, k:] % P; assert ((Um @ V - A) % P == 0).all(); return Um, V
def gammas(l):
    s = 1 << l; G = []
    for i in range(l):
        g = np.zeros((s, s), dtype=np.int64)
        for S in range(s): g[S ^ (1 << i), S] = ((-1) ** bin(S & ((1 << i) - 1)).count("1")) % P
        G.append(g)
    return G
def build(l, H, r, constant=False):
    D = l - H; coef = {}
    for S in range(1 << l):
        if bin(S).count("1") <= D: coef[S] = np.random.randint(0, P, size=(r, r)) if not constant else np.zeros((r, r), dtype=np.int64)
    coef[0] = np.eye(r, dtype=np.int64)
    vals = {z: sum((c for S, c in coef.items() if S & z == S), np.zeros((r, r), dtype=np.int64)) % P for z in range(1 << l)}
    blocks = []; Us = []; Vs = []
    for z in range(1, 1 << l):
        sgn = (-1) ** (bin(z).count("1") + 1); Uz, Vz = rank_factor((sgn * vals[z]) % P)
        if Uz.shape[1]: blocks += [z] * Uz.shape[1]; Us.append(Uz); Vs.append(Vz)
    U = np.concatenate(Us, axis=1) % P; V = np.concatenate(Vs, axis=0) % P; assert ((U @ V - np.eye(r, dtype=np.int64)) % P == 0).all()
    s = 1 << l; G = gammas(l)
    while True:
        t = [random.randrange(1, P) for _ in range(l)]
        if all(sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P for z in range(1, 1 << l)): break
    Np = len(blocks); T = np.zeros((Np * s, Np * s), dtype=np.int64); Ti = np.zeros_like(T)
    for k_, z in enumerate(blocks):
        Dz = sum(t[i] * G[i] for i in range(l) if (z >> i) & 1) % P; Lz = sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P
        T[k_ * s:(k_ + 1) * s, k_ * s:(k_ + 1) * s] = Dz; Ti[k_ * s:(k_ + 1) * s, k_ * s:(k_ + 1) * s] = (Dz * pow(Lz, P - 2, P)) % P
    Ut = np.kron(U, np.eye(s, dtype=np.int64)) % P; Vt = np.kron(V, np.eye(s, dtype=np.int64)) % P; zb = np.array(blocks)
    Pd = [np.repeat(((zb >> i) & 1).astype(np.int64), s) for i in range(l)]
    return dict(l=l, H=H, r=r, s=s, Np=Np, U=Ut, V=Vt, T=T, Ti=Ti, Pd=Pd)

for (l, H, r, const) in ((3, 3, 1, True), (3, 3, 2, True), (4, 3, 1, False), (4, 3, 2, False), (4, 4, 1, True), (4, 4, 2, True), (5, 4, 1, False), (5, 4, 1, False)):
    B = build(l, H, r, constant=const); s = B["s"]; rs = r * s; U, V, T, Ti, Pd = B["U"], B["V"], B["T"], B["Ti"], B["Pd"]
    Wm = col_basis(np.concatenate([(V * Pd[i][:, None]) % P for i in range(l)], axis=1)); dW = Wm.shape[1]; assert dW >= H * rs
    top = (U @ Ti) % P; lower = np.concatenate([((U * Pd[j][None, :]) % P) @ Ti % P for j in range(l)], axis=0); R = np.concatenate([top, lower], axis=0)
    rR = rank_mod((R @ Wm) % P); rL = rank_mod((lower @ Wm) % P); assert rR >= 2 * rs and rL >= rs
    cur = Wm.copy(); kill = 0
    for q in range(1, 2 * H):
        cur = (T @ cur) % P
        if ((R @ cur) % P == 0).all() and kill == q - 1: kill = q
    assert kill >= 2 * H - 6
    K = Wm.copy(); dims = [dW]
    for m in range(1, 2 * H - 5):
        K = col_basis(np.concatenate([Wm, (T @ K) % P], axis=1)); dims.append(K.shape[1]); assert dims[-1] - dims[-2] >= 2 * rs
    ann = np.concatenate([U] + [(U * Pd[j][None, :]) % P for j in range(l)], axis=0); assert ((ann @ K) % P == 0).all()
    rA = rank_mod(ann); assert rA >= (H + 1) * rs and B["Np"] >= (6 * H - 11) * r
    print(f"l = {l}, H = {H}, r = {r}, {'M = I' if const else 'random M'}: N' = {B['Np']} = {B['Np'] / r:.0f} r (claim >= {6 * H - 11} r; target {2 ** H - 1} r); dim W = {dW / rs:.0f} rs; rank of R on W = {rR / rs:.2f} rs (lower rows alone {rL / rs:.2f} rs); R T^q W = 0 for q <= {kill} (needed {2 * H - 6}); dim K_m / rs = {[round(d / rs, 2) for d in dims]}; annihilator rank {rA / rs:.0f} rs; dim K + annihilator = {(dims[-1] + rA) / rs:.0f} rs")
