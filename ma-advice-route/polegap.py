#!/usr/bin/env python3
"""Project 231 (post 20351869): small exact checks (self-contained).

 P1  eta: the largest correlation of R_i R_j (distinct lists of simple poles, inverse zero at zero) with random
     binary quadratic signs over GF(2^n), n = 10, 12, in units of 2^(-n/4).
 P2  Worst-case coefficients: for a pair i != j and coefficient spaces V_i, V_j (all real tables of a affine bits and
     mq quadratic bits, different bits for i and j) the largest value of |E R_i R_j Q_i Q_j| / (|Q_i| |Q_j|) is the top
     singular value of the normalised atom-by-atom matrix; computed exactly (float SVD of an exact integer matrix).
     Then for J signs: the extreme eigenvalues of the block Gram, i.e. the exact range of |S|^2 / sum |Q_j|^2.
 P3  The limitation: with Tr(c/(x + alpha)) replaced by Tr(c b_alpha), the average over all b of |S_b|^2 equals
     sum_j |Q_j|^2 exactly (GF(2^6), two poles, all 4096 choices; integers), and the minimum over b is <= that.
 P4  The partition recursion on 18 bits (k = 10, three quadratic generators, one planted combination of polar rank 4):
     final cells are affine, at most 2 generators remain, every nonzero combination has polar rank >= k on the cell,
     the Gram matrix of the Walsh signs on sampled cells is >= I/2, and the Walsh one-norm bound holds."""
import itertools, random
import numpy as np
random.seed(231); np.random.seed(231)
class GF:
    def __init__(self, n):
        self.n = n; self.N = 1 << n
        for low in range(1, self.N, 2):
            if self._irreducible(self.N | low): break
        g = next(c for c in range(2, self.N) if self._order_full(c))
        exp = np.zeros(2 * self.N, dtype=np.int64); log = np.zeros(self.N, dtype=np.int64); x = 1
        for i in range(self.N - 1): exp[i] = x; log[x] = i; x = self._mul(x, g)
        exp[self.N - 1:2 * self.N - 2] = exp[:self.N - 1]; self.exp, self.log = exp, log; self.xs = np.arange(self.N)
        inv = np.zeros(self.N, dtype=np.int64); inv[1:] = exp[(self.N - 1 - log[1:]) % (self.N - 1)]; self.inv = inv
        tr = np.zeros(self.N, dtype=np.int64); y = self.xs.copy()
        for _ in range(n): tr ^= y; y = self.mul(y, y)
        self.tr = tr
    def _mul(self, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> self.n: a ^= self.mod
        return r
    def _irreducible(self, mod):
        self.mod = mod; y = 2
        for i in range(1, self.n + 1):
            y = self._mul(y, y)
            if i < self.n and self.n % i == 0 and y == 2: return False
        return y == 2
    def _order_full(self, c):
        x = 1
        for i in range(1, self.N):
            x = self._mul(x, c)
            if x == 1: return i == self.N - 1
        return False
    def mul(self, a, b):
        a = np.asarray(a, dtype=np.int64); b = np.asarray(b, dtype=np.int64); return np.where((a == 0) | (b == 0), 0, self.exp[self.log[a] + self.log[b]])
    def pole_sign(self, lst):
        """lst: dict alpha -> c.  Sign of Tr(sum c/(x + alpha)), inverse zero at zero."""
        acc = np.zeros(self.N, dtype=np.int64)
        for al, c in lst.items(): acc ^= self.mul(c, self.inv[self.xs ^ al])
        return 1 - 2 * self.tr[acc]
def bits_of(n): return np.array([[(x >> i) & 1 for i in range(n)] for x in range(1 << n)], dtype=np.int64)
def rand_quad(bits, n):
    Qm = np.triu(np.random.randint(0, 2, size=(n, n))); return ((bits @ Qm) * bits).sum(axis=1) & 1
def rand_list(K, npoles): return {al: random.randrange(1, K.N) for al in random.sample(range(K.N), npoles)}

for n in (10, 12):
    K = GF(n); bits = bits_of(n); print(f"n = {n}")
    # P1
    worst = 0.0
    for _ in range(12):
        Ri = K.pole_sign(rand_list(K, random.randint(1, 4))); Rj = K.pole_sign(rand_list(K, random.randint(1, 4))); prod = (Ri * Rj).astype(np.float64)
        for _q in range(150): worst = max(worst, abs(float((prod * (1 - 2 * rand_quad(bits, n))).sum())) / K.N)
    print(f"  P1: largest correlation of R_i R_j with a random quadratic sign (12 pairs x 150 forms): {worst:.4f} = {worst / 2 ** (-n / 4):.3f} * 2^(-n/4)")
    # P2
    for a, mq in ((2, 1), (2, 2), (3, 2)):
        J = 4; Rs = [np.ones(K.N, dtype=np.int64)] + [K.pole_sign(rand_list(K, random.randint(1, 3))) for _ in range(J - 1)]; labels = []
        for j in range(J):
            lab = np.zeros(K.N, dtype=np.int64)
            for _b in range(a): lab = 2 * lab + ((bits @ np.random.randint(0, 2, size=n)) & 1)
            for _b in range(mq): lab = 2 * lab + rand_quad(bits, n)
            labels.append(lab)
        A = 1 << (a + mq); blocks = []; sizes = []
        for j in range(J):
            ind = np.zeros((A, K.N)); ind[labels[j], np.arange(K.N)] = 1.0; cnt = ind.sum(axis=1); keep = cnt > 0
            blocks.append((ind[keep] / np.sqrt(cnt[keep])[:, None]) * Rs[j][None, :]); sizes.append(int(keep.sum()))
        Bm = np.concatenate(blocks, axis=0); Gm = Bm @ Bm.T; ev = np.linalg.eigvalsh(Gm); top = 0.0; off = 0
        for i in range(J):
            for j in range(i):
                sv = np.linalg.svd(blocks[i] @ blocks[j].T, compute_uv=False)[0]; top = max(top, sv)
        print(f"  P2: a = {a} affine + {mq} quadratic bits per coefficient, J = {J}: worst pair ratio |E R_i R_j Q_i Q_j| / (|Q_i||Q_j|) = {top:.4f} = {top / 2 ** (-n / 4):.2f} * 2^(-n/4); |S|^2 / sum |Q_j|^2 ranges over [{ev[0]:.4f}, {ev[-1]:.4f}]")
# P3
K = GF(6); bits = bits_of(6); poles = random.sample(range(K.N), 2); J = 4
res = [{}, {poles[0]: 3}, {poles[1]: 5}, {poles[0]: 3, poles[1]: 9}]          # distinct residue lists, the first constant
Qs = [np.random.randint(-3, 4, size=4)[2 * ((bits @ np.random.randint(0, 2, size=6)) & 1) + rand_quad(bits, 6)] for _ in range(J)]
tot = 0; mn = None
for b0 in range(K.N):
    for b1 in range(K.N):
        bmap = {poles[0]: b0, poles[1]: b1}; S = np.zeros(K.N, dtype=np.int64)
        for j in range(J):
            sgn = 1
            for al, c in res[j].items(): sgn *= 1 - 2 * int(K.tr[K.mul(c, bmap[al])])
            S += sgn * Qs[j]
        v = int((S * S).sum()); tot += v; mn = v if mn is None else min(mn, v)
diag = sum(int((q * q).sum()) for q in Qs)
print(f"P3: sum over all 4096 choices of b of |S_b|^2 = {tot} = 4096 * sum |Q_j|^2 = {4096 * diag}: {tot == 4096 * diag}; smallest |S_b|^2 = {mn} <= {diag}: {mn <= diag}")
assert tot == 4096 * diag and mn <= diag
# P4
n = 18; kk = 10
def gf2_null(M):
    """Basis (columns) of the null space of M over GF(2)."""
    M = M.copy() % 2; r, c = M.shape; piv = []; row = 0
    for col in range(c):
        nz = np.nonzero(M[row:, col])[0]
        if len(nz) == 0: continue
        p = row + nz[0]; M[[row, p]] = M[[p, row]]; o = np.nonzero(M[:, col])[0]; o = o[o != row]; M[o] ^= M[row]; piv.append(col); row += 1
        if row == r: break
    free = [cidx for cidx in range(c) if cidx not in piv]; N = np.zeros((c, len(free)), dtype=np.int64)
    for t, f in enumerate(free):
        N[f, t] = 1
        for rr, pc in enumerate(piv): N[pc, t] = M[rr, f]
    return N
def gf2_rank(M): return M.shape[1] - gf2_null(M).shape[1]
def complement(N, dim):
    """Columns completing the columns of N to a basis of GF(2)^dim."""
    cols = [N[:, i] for i in range(N.shape[1])]; out = []
    for e in range(dim):
        v = np.zeros(dim, dtype=np.int64); v[e] = 1; M = np.array(cols + [v]).T
        if gf2_rank(M) == len(cols) + 1: cols.append(v); out.append(v)
    return np.array(out, dtype=np.int64).T.reshape(dim, len(out))
def qeval(A, l, c, X): return (((X @ A) * X).sum(axis=1) + X @ l + c) & 1
A1, A2 = [np.triu(np.random.randint(0, 2, size=(n, n))) for _ in range(2)]; Lr = np.random.randint(0, 2, size=(4, n)); A3 = (A1 + A2 + Lr[:2].T @ Lr[2:]) % 2
gens0 = [(A1, np.random.randint(0, 2, size=n), 0), (A2, np.random.randint(0, 2, size=n), 0), (A3, np.random.randint(0, 2, size=n), 1)]
final = []
def recurse(x0, Bz, gens, depth):
    dim = Bz.shape[1]
    for w in range(1, 1 << len(gens)):
        A = sum(gens[g][0] for g in range(len(gens)) if (w >> g) & 1) % 2; l = sum(gens[g][1] for g in range(len(gens)) if (w >> g) & 1) % 2; c = sum(gens[g][2] for g in range(len(gens)) if (w >> g) & 1) % 2
        pol = (Bz.T @ ((A + A.T) % 2) @ Bz) % 2
        if gf2_rank(pol) < kk:
            Nr = gf2_null(pol); Cc = complement(Nr, dim); drop = max(g for g in range(len(gens)) if (w >> g) & 1); rest = [gens[g] for g in range(len(gens)) if g != drop]
            for rep in itertools.product((0, 1), repeat=Cc.shape[1]):
                y0 = (Cc @ np.array(rep, dtype=np.int64)) % 2 if Cc.shape[1] else np.zeros(dim, dtype=np.int64); x1 = (x0 + Bz @ y0) % 2; B1 = (Bz @ Nr) % 2
                # on the coset the combination is affine: value(z) = v0 + lam.z
                v0 = int(qeval(A, l, c, x1[None, :])[0]); lam = np.array([int(qeval(A, l, c, ((x1 + B1[:, t]) % 2)[None, :])[0]) ^ v0 for t in range(B1.shape[1])], dtype=np.int64)
                Z = np.random.randint(0, 2, size=(64, B1.shape[1])); assert (qeval(A, l, c, (x1[None, :] + Z @ B1.T) % 2) == (v0 + Z @ lam) % 2).all()
                if not lam.any(): recurse(x1, B1, rest, depth + 1)
                else:
                    Kl = gf2_null(lam[None, :]); t0 = int(np.nonzero(lam)[0][0]); recurse(x1, (B1 @ Kl) % 2, rest, depth + 1); recurse((x1 + B1[:, t0]) % 2, (B1 @ Kl) % 2, rest, depth + 1)
            return
    final.append((x0, Bz, gens))
recurse(np.zeros(n, dtype=np.int64), np.eye(n, dtype=np.int64), gens0, 0)
vol = sum(2.0 ** (c[1].shape[1] - n) for c in final); codims = sorted({n - c[1].shape[1] for c in final}); ngen = sorted({len(c[2]) for c in final}); minev = 9.9; worst1 = 0.0
for x0, Bz, gens in random.sample(final, min(6, len(final))):
    dim = Bz.shape[1]; Y = bits_of(dim); Xc = (x0[None, :] + Y @ Bz.T) % 2; gv = [qeval(*g, Xc) for g in gens]; ell = len(gens)
    signs = np.array([1 - 2 * (sum((gv[g] for g in range(ell) if (w >> g) & 1), np.zeros(1 << dim, dtype=np.int64)) & 1) for w in range(1 << ell)], dtype=np.float64); Gm = signs @ signs.T / (1 << dim); minev = min(minev, float(np.linalg.eigvalsh(Gm)[0]))
    for _ in range(20):
        coef = np.random.randn(1 << ell); Qv = coef @ signs; worst1 = max(worst1, float(np.abs(coef).sum() / (np.sqrt((Qv * Qv).mean()) * 2 ** (ell / 2) * np.sqrt(2))))
print(f"P4: {len(final)} final cells, total measure {vol:.6f}; codimensions {codims} (bound for one elimination: k = {kk}); generators left {ngen}; smallest Gram eigenvalue on sampled cells {minev:.3f} (>= 0.5); largest one-norm / (2^(l/2) sqrt2 |Q|) = {worst1:.3f} (<= 1)")
assert abs(vol - 1) < 1e-9 and minev >= 0.5 and worst1 <= 1 and max(ngen) <= 2 and max(codims) <= kk
