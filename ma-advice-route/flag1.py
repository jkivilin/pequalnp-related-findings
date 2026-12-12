#!/usr/bin/env python3
"""Project 226 (post 20351470): the first flag level by successive projections, built explicitly; higher-level tests.

For random r x r matrix polynomials M on l bits, degree <= l - H, M(0) = I, over GF(P):
 F1  B_i = row span of the V_z with first(z) = i;  rank [P_1 V | ... | P_l V] >= sum_i dim B_i >= H r.
 F2  The construction: projections A_i onto B_i compatible with the current flag (D_j A_i = D_j cap B_i), built from an
     adapted basis; Q = prod (I - z_i A_i) in order; Q(0) = I; V_z Q(z) = 0 for z != 0; the flag update
     D'_j = D_j + (D_(j-1) cap B_i); the potential sum_(j>=1) dim D_j grows by exactly dim B_i; at the end D_H is everything.
 F3  Consequence (mine): sum_z rank M(z) >= (2H + 2) r for H >= 3 (the count H r + H r + r + r).
 F4  Higher levels: with B_S = row span of the V_z whose first j ones are exactly S (|S| = j):
     (a) sum_(|S|=j) dim B_S against C(H, j) r;  (b) rank of the pure level [P_S V]_(|S|=j) against C(H, j) r;
     (c) rank of all levels <= j against r sum_(i<=j) C(H, i) (the flag conjecture)."""
import itertools, random, sys
from math import comb
import numpy as np
sys.path.insert(0, ".")
random.seed(226); np.random.seed(226)

def rref(A, p):
    A = np.array(A, dtype=np.int64).reshape(-1, A.shape[1] if hasattr(A, "shape") and A.ndim == 2 else len(A[0])) % p; rows, cols = A.shape; rk = 0; piv = []
    for c in range(cols):
        nz = np.nonzero(A[rk:, c])[0]
        if len(nz) == 0: continue
        pr = rk + nz[0]; A[[rk, pr]] = A[[pr, rk]]; A[rk] = (A[rk] * pow(int(A[rk, c]), p - 2, p)) % p
        o = np.nonzero(A[:, c])[0]; o = o[o != rk]
        if len(o): A[o] = (A[o] - np.outer(A[o, c], A[rk])) % p
        piv.append(c); rk += 1
        if rk == rows: break
    return A[:rk], piv
def rk(A, p, r): return 0 if len(A) == 0 else rref(np.array(A).reshape(-1, r), p)[0].shape[0]
def span_sum(X, Y, p, r):
    Z = np.concatenate([np.array(X).reshape(-1, r), np.array(Y).reshape(-1, r)], axis=0)
    return rref(Z, p)[0] if len(Z) else np.zeros((0, r), dtype=np.int64)
def nullspace_left(A, p):
    """Rows x with x A = 0."""
    A = np.array(A, dtype=np.int64) % p; n, m = A.shape; aug = np.concatenate([A, np.eye(n, dtype=np.int64)], axis=1); R, piv = rref(aug, p)
    return np.array([row[m:] for row in R if not row[:m].any()], dtype=np.int64).reshape(-1, n)
def intersect(X, Y, p, r):
    X = np.array(X, dtype=np.int64).reshape(-1, r); Y = np.array(Y, dtype=np.int64).reshape(-1, r)
    if len(X) == 0 or len(Y) == 0: return np.zeros((0, r), dtype=np.int64)
    N = nullspace_left(np.concatenate([X, Y], axis=0), p)                 # a X + b Y = 0
    if len(N) == 0: return np.zeros((0, r), dtype=np.int64)
    vecs = (N[:, :len(X)] @ X) % p; return rref(vecs, p)[0]
def extend(base, target, p, r):
    """Vectors of 'target' extending 'base' to a basis of base + target."""
    cur = np.array(base, dtype=np.int64).reshape(-1, r); out = []
    for v in np.array(target, dtype=np.int64).reshape(-1, r):
        if rk(np.concatenate([cur, v[None, :]], axis=0), p, r) > len(cur): cur = np.concatenate([cur, v[None, :]], axis=0); out.append(v)
    return np.array(out, dtype=np.int64).reshape(-1, r)
def inv_mod(G, p):
    n = G.shape[0]; R, piv = rref(np.concatenate([G % p, np.eye(n, dtype=np.int64)], axis=1), p); assert piv[:n] == list(range(n)); return R[:, n:] % p
def rank_factor(Mz, p):
    A = np.array(Mz, dtype=np.int64) % p; r = A.shape[0]; R, piv = rref(A, p)       # A = A[:, piv] * R  (R = reduced rows)
    if len(piv) == 0: return np.zeros((r, 0), dtype=np.int64), np.zeros((0, r), dtype=np.int64)
    Um = A[:, piv]; assert ((Um @ R - A) % p == 0).all(); return Um, R
def rand_M(l, D, r, p, dens=0.7):
    coef = {S: (np.random.randint(0, p, size=(r, r)) if random.random() < dens else np.zeros((r, r), dtype=np.int64)) for S in range(1 << l) if bin(S).count("1") <= D}
    coef[0] = np.eye(r, dtype=np.int64); return coef
def values(coef, l, r, p):
    return {z: sum((c for S, c in coef.items() if S & z == S), np.zeros((r, r), dtype=np.int64)) % p for z in range(1 << l)}
first = lambda z: (z & -z).bit_length() - 1

cnt = 0; stats = dict(eq1=0, level_a_viol={}, level_b_viol={}, level_c_viol=0, bound=0)
for trial in range(260):
    P = random.choice((2, 3, 10007)); l = random.randint(2, 5); H = random.randint(1, l); r = random.randint(1, 3)
    coef = rand_M(l, l - H, r, P, dens=random.choice((0.3, 0.7, 1.0))); vals = values(coef, l, r, P)
    Vz = {}; Uz = {}
    for z in range(1, 1 << l):
        sgn = (-1) ** (bin(z).count("1") + 1); Uz[z], Vz[z] = rank_factor((sgn * vals[z]) % P, P)
    assert (sum(((Uz[z] @ Vz[z]) for z in Vz), np.zeros((r, r), dtype=np.int64)) % P == np.eye(r, dtype=np.int64)).all()
    Bi = [rref(np.concatenate([Vz[z] for z in Vz if first(z) == i] + [np.zeros((0, r), dtype=np.int64)], axis=0), P)[0] if any(first(z) == i and len(Vz[z]) for z in Vz) else np.zeros((0, r), dtype=np.int64) for i in range(l)]
    sumB = sum(len(b) for b in Bi)
    big = np.concatenate([np.concatenate([Vz[z] * ((z >> i) & 1) for i in range(l)], axis=1) for z in Vz if len(Vz[z])], axis=0)
    rW = rref(big, P)[0].shape[0]; assert rW >= sumB >= H * r; stats["eq1"] += sumB == H * r
    # F2: the construction
    coefQ = {0: np.eye(r, dtype=np.int64)}                           # Q = sum_S c_S z^S
    def flag(cq):
        mx = max(bin(S).count("1") for S in cq); D = []
        for j in range(mx + 2):
            rows = [cq[S] for S in cq if bin(S).count("1") >= j]
            D.append(rref(np.concatenate(rows, axis=0), P)[0] if rows else np.zeros((0, r), dtype=np.int64))
        return D
    pot = 0
    for i in range(l):
        D = flag(coefQ); B = Bi[i]
        # adapted basis of B, and a complement K compatible with the flag
        Bbasis = np.zeros((0, r), dtype=np.int64); Kbasis = np.zeros((0, r), dtype=np.int64)
        for j in range(len(D) - 1, -1, -1):
            DjB = intersect(D[j], B, P, r); Bbasis = np.concatenate([Bbasis, extend(Bbasis, DjB, P, r)], axis=0)
            lower = span_sum(D[j + 1] if j + 1 < len(D) else np.zeros((0, r), dtype=np.int64), DjB, P, r)
            Kbasis = np.concatenate([Kbasis, extend(np.concatenate([lower, Kbasis], axis=0), D[j], P, r)], axis=0)
        Bbasis = np.concatenate([Bbasis, extend(Bbasis, B, P, r)], axis=0)
        assert len(Bbasis) == len(B) and len(Bbasis) + len(Kbasis) == r
        G = np.concatenate([Bbasis, Kbasis], axis=0); Ginv = inv_mod(G, P); E = np.diag([1] * len(Bbasis) + [0] * len(Kbasis)); A = (Ginv @ E @ G) % P
        assert ((A @ A - A) % P == 0).all() and (len(B) == 0 or ((B @ A - B) % P == 0).all())
        for j in range(len(D)):
            if len(D[j]): assert rk(np.concatenate([(D[j] @ A) % P, intersect(D[j], B, P, r)], axis=0), P, r) == len(intersect(D[j], B, P, r))
        new = dict(coefQ)
        for S, c in coefQ.items(): new[S | (1 << i)] = (-(c @ A)) % P
        coefQ = new; D2 = flag(coefQ)
        for j in range(1, len(D2)):
            exp_ = span_sum(D[j] if j < len(D) else np.zeros((0, r), dtype=np.int64), intersect(D[j - 1], B, P, r) if j - 1 < len(D) else np.zeros((0, r), dtype=np.int64), P, r)
            assert len(D2[j]) == len(exp_) == rk(np.concatenate([D2[j], exp_], axis=0), P, r) if len(D2[j]) or len(exp_) else True
        newpot = sum(len(D2[j]) for j in range(1, len(D2))); assert newpot - pot == len(B); pot = newpot
    Qval = lambda z: sum((c for S, c in coefQ.items() if S & z == S), np.zeros((r, r), dtype=np.int64)) % P
    assert (Qval(0) == np.eye(r, dtype=np.int64)).all() and all(((Vz[z] @ Qval(z)) % P == 0).all() for z in Vz)
    Dfin = flag(coefQ); assert len(Dfin) > H and len(Dfin[H]) == r and pot == sumB
    tot = sum(rk(vals[z], P, r) for z in range(1 << l))
    if H >= 3: assert tot >= (2 * H + 2) * r; stats["bound"] += 1
    # F4: higher levels
    for j in range(1, H + 1):
        subsets = [S for S in range(1 << l) if bin(S).count("1") == j]
        def firstj(z):
            S = 0; c = 0
            for i in range(l):
                if (z >> i) & 1: S |= 1 << i; c += 1
                if c == j: return S
            return None
        a_val = sum(rk(np.concatenate([Vz[z] for z in Vz if firstj(z) == S] + [np.zeros((0, r), dtype=np.int64)], axis=0), P, r) if any(firstj(z) == S and len(Vz[z]) for z in Vz) else 0 for S in subsets)
        pure = np.concatenate([np.concatenate([Vz[z] * int((z & S) == S) for S in subsets], axis=1) for z in Vz if len(Vz[z])], axis=0); b_val = rref(pure, P)[0].shape[0]
        tgt = comb(H, j) * r
        if a_val < tgt: stats["level_a_viol"][j] = stats["level_a_viol"].get(j, 0) + 1
        if b_val < tgt: stats["level_b_viol"][j] = stats["level_b_viol"].get(j, 0) + 1
        if j < H:
            allS = [S for S in range(1 << l) if bin(S).count("1") <= j]
            full = np.concatenate([np.concatenate([Vz[z] * int((z & S) == S) for S in allS], axis=1) for z in Vz if len(Vz[z])], axis=0)
            if rref(full, P)[0].shape[0] < r * sum(comb(H, i) for i in range(j + 1)): stats["level_c_viol"] += 1
    cnt += 1
print(f"F1-F2: {cnt} random M (GF(2), GF(3), GF(10007); l = 2..5; every H; r = 1..3): rank [P_i V] >= sum dim B_i >= H r (equality sum dim B_i = H r in {stats['eq1']}); compatible projections exist and were built at every step; Q(0) = I and V_z Q(z) = 0; the flag update and the potential increment dim B_i hold at every step; D_H is the whole space at the end")
print(f"F3: sum_z rank M(z) >= (2H + 2) r in all {stats['bound']} cases with H >= 3")
print(f"F4: violations of (a) sum_(|S|=j) dim B_S >= C(H,j) r, by level j: {stats['level_a_viol'] or 'none'}; of (b) pure level rank >= C(H,j) r: {stats['level_b_viol'] or 'none'}; of (c) the flag conjecture: {stats['level_c_viol']}")
