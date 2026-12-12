#!/usr/bin/env python3
"""Project 228, second run: the rank of R on W for degenerate and larger instances (H = 4, and H = 5 tight case)."""
import random, sys
import numpy as np
import six_h as S
P = S.P
def build_custom(l, H, r, coef):
    vals = {z: sum((c for Sx, c in coef.items() if Sx & z == Sx), np.zeros((r, r), dtype=np.int64)) % P for z in range(1 << l)}
    blocks = []; Us = []; Vs = []
    for z in range(1, 1 << l):
        sgn = (-1) ** (bin(z).count("1") + 1); Uz, Vz = S.rank_factor((sgn * vals[z]) % P)
        if Uz.shape[1]: blocks += [z] * Uz.shape[1]; Us.append(Uz); Vs.append(Vz)
    U = np.concatenate(Us, axis=1) % P; V = np.concatenate(Vs, axis=0) % P; assert ((U @ V - np.eye(r, dtype=np.int64)) % P == 0).all()
    s = 1 << l; G = S.gammas(l)
    while True:
        t = [random.randrange(1, P) for _ in range(l)]
        if all(sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P for z in range(1, 1 << l)): break
    Np = len(blocks); T = np.zeros((Np * s, Np * s), dtype=np.int64); Ti = np.zeros_like(T)
    for k_, z in enumerate(blocks):
        Dz = sum(t[i] * G[i] for i in range(l) if (z >> i) & 1) % P; Lz = sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P
        T[k_ * s:(k_ + 1) * s, k_ * s:(k_ + 1) * s] = Dz; Ti[k_ * s:(k_ + 1) * s, k_ * s:(k_ + 1) * s] = (Dz * pow(Lz, P - 2, P)) % P
    zb = np.array(blocks); Pd = [np.repeat(((zb >> i) & 1).astype(np.int64), s) for i in range(l)]
    return Np, np.kron(U, np.eye(s, dtype=np.int64)) % P, np.kron(V, np.eye(s, dtype=np.int64)) % P, T, Ti, Pd, s
def product_poly(l, r, killers):
    """M = diag_k prod_{i in killers[k]} (1 - z_i)."""
    coef = {}
    for Sx in range(1 << l):
        m = np.zeros((r, r), dtype=np.int64)
        for k in range(r):
            if all(((Sx >> i) & 1) == 0 or i in killers[k] for i in range(l)): m[k, k] = (-1) ** bin(Sx).count("1")
        if m.any(): coef[Sx] = m % P
    return coef
def sparse_random(l, D, r, dens):
    coef = {Sx: (np.random.randint(0, P, size=(r, r)) if random.random() < dens else np.zeros((r, r), dtype=np.int64)) for Sx in range(1 << l) if bin(Sx).count("1") <= D}
    coef[0] = np.eye(r, dtype=np.int64); return coef
def lowrank_random(l, D, r):
    coef = {0: np.eye(r, dtype=np.int64)}
    for Sx in range(1, 1 << l):
        if bin(Sx).count("1") <= D:
            u = np.random.randint(0, P, size=(r, 1)); v = np.random.randint(0, P, size=(1, r)); coef[Sx] = (u @ v) % P
    return coef
random.seed(2282); np.random.seed(2282)
cases = [("M = diag of products, l = 5, H = 4, r = 1", 5, 4, 1, product_poly(5, 1, [[0]])),
         ("M = diag of two different products, l = 5, H = 4, r = 2", 5, 4, 2, product_poly(5, 2, [[0], [3]])),
         ("sparse random, l = 5, H = 4, r = 2", 5, 4, 2, sparse_random(5, 1, 2, 0.4)),
         ("rank-one coefficients, l = 5, H = 4, r = 2", 5, 4, 2, lowrank_random(5, 1, 2)),
         ("sparse random, l = 5, H = 4, r = 1", 5, 4, 1, sparse_random(5, 1, 1, 0.5)),
         ("M = I, l = 5, H = 5, r = 1", 5, 5, 1, {0: np.eye(1, dtype=np.int64)}),
         ("product, l = 6, H = 4, r = 1", 6, 4, 1, product_poly(6, 1, [[1, 4]]))]
for name, l, H, r, coef in cases:
    Np, U, V, T, Ti, Pd, s = build_custom(l, H, r, coef); rs = r * s
    Wm = S.col_basis(np.concatenate([(V * Pd[i][:, None]) % P for i in range(l)], axis=1)); dW = Wm.shape[1]
    top = (U @ Ti) % P; lower = np.concatenate([((U * Pd[j][None, :]) % P) @ Ti % P for j in range(l)], axis=0); R = np.concatenate([top, lower], axis=0)
    rR = S.rank_mod((R @ Wm) % P); rL = S.rank_mod((lower @ Wm) % P)
    T2V = (T @ ((T @ V) % P)) % P; inW = S.rank_mod(np.concatenate([Wm, T2V], axis=1)) == dW; killed = ((R @ T2V) % P == 0).all()
    K = Wm.copy(); dims = [dW]
    for m in range(1, 2 * H - 5):
        K = S.col_basis(np.concatenate([Wm, (T @ K) % P], axis=1)); dims.append(K.shape[1])
    ann = np.concatenate([U] + [(U * Pd[j][None, :]) % P for j in range(l)], axis=0); rA = S.rank_mod(ann)
    print(f"{name}: N' = {Np / r:.0f} r (target {2 ** H - 1} r); dim W = {dW / rs:.0f} rs; rank R on W = {rR / rs:.2f} rs = dim W - {(dW - rR) / rs:.2f} rs; lower rows {rL / rs:.2f} rs; T^2 V inside W: {inW}, killed by R: {killed}; dim K_m/rs = {[round(d / rs, 2) for d in dims]}; annihilator {rA / rs:.0f} rs; sum {(dims[-1] + rA) / rs:.0f} rs", flush=True)
