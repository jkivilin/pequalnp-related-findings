#!/usr/bin/env python3
"""Project 229 (post 20351743): self-contained exact tests.

A1  The identity a_d = sum_{e=d..m} C(m-d, e-d) (-1)^(e+1)/e = (-1)^(d+1)/(d C(m, d))  (fractions, m <= 12).
A2  The specialised lower block: B_ji = sum_{y != 0} (-1)^(|y|+1) y_j y_i (sum_k y_k Gamma_k)/|y| equals
    (a_1 - a_2) Gamma_j + a_2 G on the diagonal and (a_2 - a_3)(Gamma_j + Gamma_i) + a_3 G off it; on tuples with
    sum c_i = sum Gamma_i c_i = 0 the output is N_j c_j, N_j = alpha Gamma_j + beta G, N_j^2 = ((alpha+beta)^2 + (m-1) beta^2) I != 0;
    the constrained space has dimension (m - 2) s and the block has rank (m - 2) s on it  (mod P, m = 3..6).
A3  The counterexample: M = (indicator of the coordinate subspace on A + the same on B)/2, |A| = |B| = H, 2H bits:
    dimension of the kernel of R on W against s, and the rank against (H - 1) s  (H = 3, 4).
A4  Random and structured matrix examples at H = 4 (l = 5, r = 1..3): the smallest value of rank(R on W)/(rs), and the
    kernel dimension; includes examples in which every minimal moment is singular.
Everything is over GF(10009) (which contains a square root of -1, used for a compact Clifford representation of
dimension 2^ceil(l/2)); Clifford coefficients are random field elements standing for indeterminates."""
import itertools, random
from fractions import Fraction as Fr
from math import comb
import numpy as np
random.seed(229); np.random.seed(229)
P = 10009
I0 = next(x for x in range(2, P) if x * x % P == P - 1)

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
    work = np.array(A, dtype=np.int64).T % P; n, m = work.shape; rk = 0; idx = list(range(n))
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
def gammas(l):
    X = np.array([[0, 1], [1, 0]], dtype=np.int64); Z = np.array([[1, 0], [0, P - 1]], dtype=np.int64); Y = np.array([[0, P - I0], [I0, 0]], dtype=np.int64); I2 = np.eye(2, dtype=np.int64)
    q = (l + 1) // 2; G = []
    for i in range(l):
        k, which = divmod(i, 2); mats = [Z] * k + [X if which == 0 else Y] + [I2] * (q - k - 1); g = np.array([[1]], dtype=np.int64)
        for mt in mats: g = np.kron(g, mt) % P
        G.append(g)
    s = 1 << q
    for i in range(l):
        assert ((G[i] @ G[i] - np.eye(s, dtype=np.int64)) % P == 0).all()
        for j in range(i): assert ((G[i] @ G[j] + G[j] @ G[i]) % P == 0).all()
    return G, s
def rank_factor(Mz):
    A = np.array(Mz, dtype=np.int64) % P; r = A.shape[0]; cols = []
    for c in range(r):
        if rank_mod(A[:, cols + [c]]) > len(cols): cols.append(c)
    if not cols: return np.zeros((r, 0), dtype=np.int64), np.zeros((0, r), dtype=np.int64)
    Um = A[:, cols]; k = len(cols); aug = np.concatenate([Um, A], axis=1) % P; rk = 0
    for c in range(k):
        nz = np.nonzero(aug[rk:, c])[0]; pr = rk + nz[0]; aug[[rk, pr]] = aug[[pr, rk]]; aug[rk] = (aug[rk] * pow(int(aug[rk, c]), P - 2, P)) % P
        o = np.nonzero(aug[:, c])[0]; o = o[o != rk]; aug[o] = (aug[o] - np.outer(aug[o, c], aug[rk])) % P; rk += 1
    return Um, aug[:k, k:] % P
def analyse(l, r, vals):
    """vals: dict z -> r x r matrix mod P with vals[0] = I.  Returns (N', dim W, rank of R on W, rank of lower rows, s)."""
    G, s = gammas(l); blocks = []; Us = []; Vs = []
    for z in range(1, 1 << l):
        sgn = (-1) ** (bin(z).count("1") + 1); Uz, Vz = rank_factor((sgn * vals[z]) % P)
        if Uz.shape[1]: blocks += [z] * Uz.shape[1]; Us.append(Uz); Vs.append(Vz)
    U = np.concatenate(Us, axis=1) % P; V = np.concatenate(Vs, axis=0) % P; assert ((U @ V - np.eye(r, dtype=np.int64)) % P == 0).all()
    while True:
        t = [random.randrange(1, P) for _ in range(l)]
        if all(sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P for z in range(1, 1 << l)): break
    Np = len(blocks); Ti = np.zeros((Np * s, Np * s), dtype=np.int64)
    for k_, z in enumerate(blocks):
        Dz = sum(t[i] * G[i] for i in range(l) if (z >> i) & 1) % P; Lz = sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P
        Ti[k_ * s:(k_ + 1) * s, k_ * s:(k_ + 1) * s] = (Dz * pow(Lz, P - 2, P)) % P
    Ut = np.kron(U, np.eye(s, dtype=np.int64)) % P; Vt = np.kron(V, np.eye(s, dtype=np.int64)) % P; zb = np.array(blocks)
    Pd = [np.repeat(((zb >> i) & 1).astype(np.int64), s) for i in range(l)]
    Wm = col_basis(np.concatenate([(Vt * Pd[i][:, None]) % P for i in range(l)], axis=1)); dW = Wm.shape[1]
    top = (Ut @ Ti) % P; lower = np.concatenate([((Ut * Pd[j][None, :]) % P) @ Ti % P for j in range(l)], axis=0)
    return Np, dW, rank_mod((np.concatenate([top, lower], axis=0) @ Wm) % P), rank_mod((lower @ Wm) % P), s
def from_coef(l, r, coef): return {z: sum((c for S, c in coef.items() if S & z == S), np.zeros((r, r), dtype=np.int64)) % P for z in range(1 << l)}

print("A1:", all(sum(Fr(comb(m - d, e - d) * (-1) ** (e + 1), e) for e in range(d, m + 1)) == Fr((-1) ** (d + 1), d * comb(m, d)) for m in range(1, 13) for d in range(1, m + 1)))
print("A2")
inv = lambda x: pow(x % P, P - 2, P)
for m in (3, 4, 5, 6):
    G, s = gammas(m); a = {d: ((-1) ** (d + 1) * inv(d * comb(m, d))) % P for d in (1, 2, 3)}; Gsum = sum(G) % P
    B = [[np.zeros((s, s), dtype=np.int64) for _ in range(m)] for _ in range(m)]
    for y in range(1, 1 << m):
        w = bin(y).count("1"); Dy = sum(G[k] for k in range(m) if (y >> k) & 1) % P; coefy = ((-1) ** (w + 1) * inv(w)) % P
        for j in range(m):
            for i in range(m):
                if (y >> j) & 1 and (y >> i) & 1: B[j][i] = (B[j][i] + coefy * Dy) % P
    ok = all(((B[j][i] - (((a[1] - a[2]) * G[j] + a[2] * Gsum) if i == j else ((a[2] - a[3]) * (G[j] + G[i]) + a[3] * Gsum))) % P == 0).all() for j in range(m) for i in range(m))
    alpha = (a[1] - 3 * a[2] + 2 * a[3]) % P; beta = (a[2] - a[3]) % P; sq = ((alpha + beta) ** 2 + (m - 1) * beta * beta) % P
    N0 = (alpha * G[0] + beta * Gsum) % P; ok2 = ((N0 @ N0 - sq * np.eye(s, dtype=np.int64)) % P == 0).all() and sq != 0
    Bfull = np.block(B) % P; cons = np.concatenate([np.concatenate([np.eye(s, dtype=np.int64)] * m, axis=1), np.concatenate(G, axis=1)], axis=0) % P
    # null space of the constraints: columns Nsp with cons @ Nsp = 0
    aug = np.concatenate([cons.T, np.eye(m * s, dtype=np.int64)], axis=1) % P; A_ = aug.copy(); rk = 0
    for c in range(2 * s):
        nz = np.nonzero(A_[rk:, c])[0]
        if len(nz) == 0: continue
        pr = rk + nz[0]; A_[[rk, pr]] = A_[[pr, rk]]; A_[rk] = (A_[rk] * pow(int(A_[rk, c]), P - 2, P)) % P
        o = np.nonzero(A_[:, c])[0]; o = o[o != rk]; A_[o] = (A_[o] - np.outer(A_[o, c], A_[rk])) % P; rk += 1
    Nsp = A_[rk:, 2 * s:].T % P; assert ((cons @ Nsp) % P == 0).all()
    q_exact = Fr((-1) ** 2, 1 * comb(m, 1)) - 3 * Fr(-1, 2 * comb(m, 2)) + 2 * Fr(1, 3 * comb(m, 3)); b_exact = Fr(-1, 2 * comb(m, 2)) - Fr(1, 3 * comb(m, 3))
    print(f"  m = {m}, s = {s}: block formulas: {ok}; N_j^2 = scalar != 0: {ok2} (exact value ({q_exact + b_exact})^2 + {m - 1}*({b_exact})^2 = {(q_exact + b_exact) ** 2 + (m - 1) * b_exact ** 2}); constrained space dimension {Nsp.shape[1]} = (m-2)s = {(m - 2) * s}; rank of the block on it: {rank_mod((Bfull @ Nsp) % P)}")
    assert ok and ok2 and Nsp.shape[1] == (m - 2) * s and rank_mod((Bfull @ Nsp) % P) == (m - 2) * s

print("A3")
half = inv(2)
for H in (3, 4):
    l = 2 * H; A = (1 << H) - 1; Bm = ((1 << H) - 1) << H
    vals = {z: np.array([[(((z & ~A) == 0) + ((z & ~Bm) == 0)) * half % P]], dtype=np.int64) for z in range(1 << l)}; assert vals[0][0, 0] == 1
    Np, dW, rR, rL, s = analyse(l, 1, vals)
    print(f"  H = {H}, l = {l} (two disjoint coordinate subspaces): N' = {Np} (2^H = {2 ** H}); dim W = {dW / s:.0f} s; rank of R on W = {rR / s:.0f} s; kernel = {(dW - rR) / s:.0f} s (the equality 'kernel = s' fails); (H - 1) s = {H - 1} s is still reached: {rR >= (H - 1) * s}")
    assert dW - rR >= 2 * s and rR >= (H - 1) * s

print("A4")
l, H = 5, 4; worst = 9.9; kers = {}; cnt = 0
def rand_coef(r, kind):
    coef = {0: np.eye(r, dtype=np.int64)}
    for S in range(1, 1 << l):
        if bin(S).count("1") <= l - H:
            if kind == "dense": c = np.random.randint(0, P, size=(r, r))
            elif kind == "rank1": c = (np.random.randint(0, P, size=(r, 1)) @ np.random.randint(0, P, size=(1, r))) % P
            elif kind == "nilp": c = np.triu(np.random.randint(0, P, size=(r, r)), 1)
            elif kind == "diag": c = np.diag(np.random.randint(0, 2, size=r) * np.random.randint(0, P, size=r))
            else: c = np.random.randint(0, P, size=(r, r)) * (np.random.rand(r, r) < 0.3)
            coef[S] = c % P
    return coef
for trial in range(120):
    r = random.choice((1, 2, 2, 3)); kind = random.choice(("dense", "rank1", "nilp", "diag", "sparse")); vals = from_coef(l, r, rand_coef(r, kind))
    Np, dW, rR, rL, s = analyse(l, r, vals); ratio = rR / (r * s); worst = min(worst, ratio); key = round((dW - rR) / (r * s), 2); kers[key] = kers.get(key, 0) + 1; cnt += 1
    assert rR >= (H - 1) * r * s
# every minimal moment singular: block diagonal of two tight scalar examples on different free sets, conjugated by a random matrix
for trial in range(6):
    r = 2; F1 = random.sample(range(l), H); F2 = random.sample(range(l), H)
    while set(F2) == set(F1): F2 = random.sample(range(l), H)
    Cm = np.random.randint(1, P, size=(2, 2));
    while (Cm[0, 0] * Cm[1, 1] - Cm[0, 1] * Cm[1, 0]) % P == 0: Cm = np.random.randint(1, P, size=(2, 2))
    det = int(Cm[0, 0] * Cm[1, 1] - Cm[0, 1] * Cm[1, 0]) % P; Ci = (np.array([[Cm[1, 1], -Cm[0, 1]], [-Cm[1, 0], Cm[0, 0]]], dtype=np.int64) * inv(det)) % P
    vals = {}
    for z in range(1 << l):
        d = np.diag([int(all(((z >> i) & 1) == 0 for i in range(l) if i not in F1)), int(all(((z >> i) & 1) == 0 for i in range(l) if i not in F2))]); vals[z] = (Cm @ d @ Ci) % P
    Np, dW, rR, rL, s = analyse(l, r, vals); worst = min(worst, rR / (r * s)); key = round((dW - rR) / (r * s), 2); kers[key] = kers.get(key, 0) + 1; cnt += 1
    assert rR >= (H - 1) * r * s
print(f"  {cnt} matrix examples at H = 4, l = 5 (dense, rank-one, nilpotent, diagonal, sparse coefficients; conjugated sums of two tight scalars with all minimal moments singular): smallest rank(R on W)/(rs) = {worst:.2f} (target H - 1 = 3); kernel dimensions seen, in units of rs: {dict(sorted(kers.items()))}")
