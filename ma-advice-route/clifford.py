#!/usr/bin/env python3
"""Project 225 (posts 20351394, 20351422): explicit construction and exact tests over prime fields.

For random r x r matrix polynomials M on l bits of degree <= l - H with M(0) = I over GF(P):
 C1  U, V from rank factorisations of (-1)^(|z|+1) M(z), z != 0:  U V = I and U diag(f(z)) V = 0 for monomials f of
     degree 1..H-1.
 C2  Clifford matrices: Gamma_i^2 = I, anticommutation; D(z)^2 = L(z) I with random t_i (standing for indeterminates);
     T = sum_i t_i P_i (x) Gamma_i;  U T^j V = 0 for 1 <= j <= 2H - 2 (and, in characteristic 2, for all j <= 2^H - 2);
     rank [V, T V, ..., T^(m-1) V] = m r s;  hence sum_z rank M(z) >= (m + 1) r.
 C3  H = 3, t_i = t^i (t random in a large field): dim W = dim sum_i im(P_i V) >= 3 r s, and the count 7 r.
 C4  The flag conjecture, in the equivalent form rank [z^S M(z)]_(z != 0; |S| <= j) >= r sum_(i<=j) C(H, i) for j < H:
     random and structured M over GF(2), GF(3), GF(10007).
 C5  The bounds themselves on random M: sum rank >= 2H r (any field), >= 2^H r (characteristic 2), >= 8r (H = 3)."""
import itertools, random
from math import comb
import numpy as np
random.seed(225)

def rank_mod(A, p):
    A = np.array(A, dtype=np.int64) % p
    if A.size == 0: return 0
    n, m = A.shape; rk = 0
    for c in range(m):
        piv = np.nonzero(A[rk:, c])[0]
        if len(piv) == 0: continue
        pr = rk + piv[0]
        if pr != rk: A[[rk, pr]] = A[[pr, rk]]
        A[rk] = (A[rk] * pow(int(A[rk, c]), p - 2, p)) % p
        rows = np.nonzero(A[:, c])[0]; rows = rows[rows != rk]
        if len(rows): A[rows] = (A[rows] - np.outer(A[rows, c], A[rk])) % p
        rk += 1
        if rk == n: break
    return rk
def rank_factor(Mz, p):
    """Mz = U V with U (r x k), V (k x r), k = rank."""
    A = np.array(Mz, dtype=np.int64) % p; r = A.shape[0]; cols = []; basis = np.zeros((0, r), dtype=np.int64)
    for c in range(r):
        if rank_mod(np.column_stack([A[:, j] for j in cols] + [A[:, c]]) if cols else A[:, [c]], p) > len(cols): cols.append(c)
    k = len(cols)
    if k == 0: return np.zeros((r, 0), dtype=np.int64), np.zeros((0, r), dtype=np.int64)
    Um = A[:, cols]; V = np.zeros((k, r), dtype=np.int64)
    # solve Um * V[:, c] = A[:, c] for each c (Um has full column rank)
    aug = np.concatenate([Um, A], axis=1) % p; rk = 0; pivs = []
    for c in range(k):
        piv = np.nonzero(aug[rk:, c])[0]; pr = rk + piv[0]; aug[[rk, pr]] = aug[[pr, rk]]
        aug[rk] = (aug[rk] * pow(int(aug[rk, c]), p - 2, p)) % p
        rows = np.nonzero(aug[:, c])[0]; rows = rows[rows != rk]; aug[rows] = (aug[rows] - np.outer(aug[rows, c], aug[rk])) % p; rk += 1
    V = aug[:k, k:] % p; assert ((Um @ V - A) % p == 0).all()
    return Um, V
def rand_M(l, D, r, p, structured=False):
    coef = {}
    if structured:
        g = random.sample(range(l), D)                                  # M = I * prod_{i in g} (1 - z_i), perturbed by a similarity
        for S in range(1 << l):
            if all((S >> i) & 1 == 0 or i in g for i in range(l)): coef[S] = (np.eye(r, dtype=np.int64) * ((-1) ** bin(S).count("1"))) % p
        return coef
    for S in range(1 << l):
        if bin(S).count("1") <= D: coef[S] = np.random.randint(0, p, size=(r, r)) if random.random() < 0.7 else np.zeros((r, r), dtype=np.int64)
    coef[0] = np.eye(r, dtype=np.int64); return coef
def values(coef, l, r, p):
    out = {}
    for z in range(1 << l):
        acc = np.zeros((r, r), dtype=np.int64)
        for S, c in coef.items():
            if S & z == S: acc = (acc + c) % p
        out[z] = acc
    return out
def gammas(l, p):
    s = 1 << l; G = []
    for i in range(l):
        g = np.zeros((s, s), dtype=np.int64)
        for S in range(s):
            sign = (-1) ** bin(S & ((1 << i) - 1)).count("1"); g[S ^ (1 << i), S] = sign % p
        G.append(g)
    return G
np.random.seed(225)

print("C1-C3")
for (P, l, H, r) in ((10007, 3, 2, 2), (10007, 4, 2, 2), (10007, 3, 3, 2), (10007, 4, 3, 1), (10007, 4, 3, 2), (2, 3, 2, 2), (2, 4, 3, 2), (2, 4, 2, 2), (3, 4, 3, 2), (3, 3, 3, 2)):
    ok_all = True; info = None
    for trial in range(3):
        coef = rand_M(l, l - H, r, P); vals = values(coef, l, r, P); s = 1 << l
        blocks = []; Us = []; Vs = []
        for z in range(1, 1 << l):
            sgn = (-1) ** (bin(z).count("1") + 1); Uz, Vz = rank_factor((sgn * vals[z]) % P, P)
            if Uz.shape[1]: blocks += [z] * Uz.shape[1]; Us.append(Uz); Vs.append(Vz)
        U = np.concatenate(Us, axis=1) % P; V = np.concatenate(Vs, axis=0) % P; Np = U.shape[1]
        assert ((U @ V - np.eye(r, dtype=np.int64)) % P == 0).all()
        zb = np.array(blocks)
        for S in range(1, 1 << l):
            if bin(S).count("1") <= H - 1:
                f = ((zb & S) == S).astype(np.int64); assert ((U @ (V * f[:, None])) % P == 0).all()
        G = gammas(l, P)
        for i in range(l):
            assert ((G[i] @ G[i] - np.eye(s, dtype=np.int64)) % P == 0).all()
            for j in range(i): assert ((G[i] @ G[j] + G[j] @ G[i]) % P == 0).all()
        # t_i random nonzero with L(z) != 0 at every nonzero z
        if P > 3:
            while True:
                t = [random.randrange(1, P) for _ in range(l)]
                if all(sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P for z in range(1, 1 << l)): break
        else:
            t = None
        if t is None:
            info = (Np, "bounds only (field too small to stand in for indeterminates)"); continue
        # T on F^(Np) (x) F^s: block k (point z) acts by D(z)
        Tm = np.zeros((Np * s, Np * s), dtype=np.int64)
        for k_, z in enumerate(blocks):
            Dz = sum(t[i] * G[i] for i in range(l) if (z >> i) & 1) % P; Tm[k_ * s:(k_ + 1) * s, k_ * s:(k_ + 1) * s] = Dz
            Lz = sum(t[i] * t[i] for i in range(l) if (z >> i) & 1) % P; assert ((Dz @ Dz - Lz * np.eye(s, dtype=np.int64)) % P == 0).all()
        Ut = np.kron(U, np.eye(s, dtype=np.int64)) % P; Vt = np.kron(V, np.eye(s, dtype=np.int64)) % P
        m = 2 * H - 1; cur = Vt.copy(); stack = [Vt]; zero_upto = 0
        for j in range(1, 2 * H + 1):
            cur = (Tm @ cur) % P; z_ = ((Ut @ cur) % P == 0).all()
            if j <= 2 * H - 2: assert z_
            if z_ and zero_upto == j - 1: zero_upto = j
            if j <= m - 1: stack.append(cur)
        rk = rank_mod(np.concatenate(stack, axis=1), P); assert rk == m * r * s and Np >= m * r
        info = (Np, f"U T^j V = 0 for j = 1..{zero_upto} (needed: 1..{2 * H - 2}); rank [V..T^(m-1)V] = {rk} = m r s with m = {m}")
        if H == 3:
            tt = random.randrange(2, P); Wcols = []
            for i in range(l):
                Pi = np.kron(np.diag(((zb >> i) & 1).astype(np.int64)), np.eye(s, dtype=np.int64)); Wcols.append((Pi @ Vt) % P)
            dW = rank_mod(np.concatenate(Wcols, axis=1), P); assert dW >= 3 * r * s and Np >= 7 * r
            info = (Np, info[1] + f"; dim W = {dW} >= 3rs = {3 * r * s}; N' = {Np} >= 7r")
    print(f"  GF({P}), l = {l}, H = {H}, r = {r}: N' = sum over z != 0 of ranks = {info[0]}; {info[1]}")

print("C4-C5")
viol = 0; cnt = 0; tightflag = 0; minr = {}
for trial in range(900):
    P = random.choice((2, 3, 10007)); l = random.randint(2, 5); H = random.randint(1, l); r = random.randint(1, 2); structured = random.random() < 0.25
    coef = rand_M(l, l - H, r, P, structured=structured); vals = values(coef, l, r, P)
    tot = sum(rank_mod(vals[z], P) for z in range(1 << l)); need = max(2 * H, (2 ** H if P == 2 else 0), (8 if H == 3 else 0), (2 if H == 1 else 0)) * r
    assert tot >= need
    key = (P, H); minr[key] = min(minr.get(key, 99.0), tot / (2 ** H * r))
    for j in range(H):
        cols = []
        for S in range(1 << l):
            if bin(S).count("1") <= j:
                for c in range(r): cols.append(np.concatenate([(vals[z][:, c] if (z & S) == S else np.zeros(r, dtype=np.int64)) for z in range(1, 1 << l)]))
        rk = rank_mod(np.stack(cols, axis=1), P); target = r * sum(comb(H, i) for i in range(j + 1))
        if rk < target: viol += 1; print("   FLAG VIOLATION", P, l, H, r, j, rk, target)
        tightflag += rk == target
    cnt += 1
print(f"  {cnt} random and structured M over GF(2), GF(3), GF(10007) (l = 2..5, every H, r = 1, 2): the proved bounds hold in all; smallest (sum of ranks)/(2^H r) seen per (field, H): " + ", ".join(f"({k[0]},{k[1]}): {v:.2f}" for k, v in sorted(minr.items()) if v < 1.6))
print(f"  flag conjecture (rank of [z^S M(z)] over z != 0, |S| <= j, against r sum_(i<=j) C(H, i), all j < H): violations {viol}; equality in {tightflag} (case, j) pairs")
