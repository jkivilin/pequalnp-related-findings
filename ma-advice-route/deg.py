#!/usr/bin/env python3
"""Project 200 (post 20348024): exact small-field checks of the twisted-character estimate and the transcript step.

D1  K = sum_j A_j^(2^(d-j)) as a formal polynomial in h_1..h_d, d = 2..6: its (d+1) d! monomials are pairwise distinct,
    the exponent logs of the j-th group are [d-j, 2d-j] minus {d}, and every total degree is < 2^(2d+1).
D2  Over GF(2^8), d = 2..5, random alpha and random twists P of degree <= d in the bits of z: for random direction
    tuples, the mean over z of the sign of the d-th difference of Tr(alpha z^(2^(d+1)-1)) + P(z) is 0 when K != 0 and
    +-1 when K = 0.
D3  Over GF(2^10), d = 2, 3, random affine splits and twists: M = sum sigma^4 of the normalised twisted sign matrix
    (numerical singular values); M^(2^(d-2)) <= the exact mean sign of the d-th difference with the first two
    directions in the split subspaces and the others in the full field (equality at d = 2); that mean is
    at most Pr[K = 0], compared with the root bound 2^(2d+1)/min|S_i|.
D4  Sub-rectangles: for random Boolean cells of small rank, restricted to random sub-rectangles (zero outside),
    the rank does not increase and |<cell, sign matrix>| <= sqrt(mass) (rank * M)^(1/4).
D5  The parity search: for every odd error set on q + 1 <= 16 addresses, halving on the parity of one half finds an
    error address in ceil(log2(q+1)) steps.  And the parameter arithmetic."""
import itertools, random
from math import log2, ceil, factorial
import numpy as np
random.seed(200); np.random.seed(200)

print("D1")
for d in range(2, 7):
    monos = set(); cnt = 0
    for j in range(d + 1):
        slots = [c for c in range(d + 1) if c != j]
        for perm in itertools.permutations(slots):
            exps = tuple(pi + d - j for pi in perm)               # log2 of the exponent of h_1..h_d
            assert sorted(exps) == [c for c in range(d - j, 2 * d - j + 1) if c != d] and sum(2 ** x for x in exps) < 2 ** (2 * d + 1)
            monos.add(exps); cnt += 1
    assert len(monos) == cnt == (d + 1) * factorial(d)
print("  d = 2..6: the (d+1) d! monomials of K are pairwise distinct; exponent logs are [d-j, 2d-j] without d; total degree < 2^(2d+1); individual exponents <= 2^(2d), below the field size when 2d < R")

def find_mod(R):
    def mm(a, b, mod):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> R: a ^= mod
        return r
    for low in range(1, 1 << R, 2):
        mod = (1 << R) | low; y = 2; ok = True
        for i in range(1, R + 1):
            y = mm(y, y, mod)
            if i < R and R % i == 0 and y == 2: ok = False; break
        if ok and y == 2: return mod
class Field:
    def __init__(self, R):
        self.R = R; self.mod = find_mod(R); self.n = 1 << R; self.el = np.arange(self.n, dtype=np.int64)
        self.sq = self.mul(self.el, self.el); assert len(np.unique(self.sq)) == self.n
        self.fr = [self.el]
        for _ in range(2 * 7): self.fr.append(self.sq[self.fr[-1]])        # fr[c][x] = x^(2^c)
        tr = np.zeros(self.n, dtype=np.int64); y = self.el.copy()
        for _ in range(R): tr ^= y; y = self.sq[y]
        self.tr = tr; assert tr.sum() == self.n // 2
    def mul(self, a, b):
        a = np.array(a, dtype=np.int64); b = np.array(b, dtype=np.int64); sh = np.broadcast(a, b).shape
        a = np.broadcast_to(a, sh).copy(); b = np.broadcast_to(b, sh).copy(); r = np.zeros(sh, dtype=np.int64)
        for _ in range(self.R):
            r ^= np.where(b & 1, a, 0); b >>= 1; a <<= 1; a ^= np.where(a >> self.R, self.mod, 0)
        return r
    def power_e(self, d):                                        # z^(2^(d+1) - 1) for all z
        out = self.el.copy()
        for c in range(1, d + 1): out = self.mul(out, self.fr[c])
        return out
    def K(self, alpha, hs, d):
        tot = 0
        for j in range(d + 1):
            slots = [c for c in range(d + 1) if c != j]; Aj = 0
            for perm in itertools.permutations(slots):
                term = self.fr[perm[0]][hs[0]]
                for i in range(1, d): term = self.mul(term, self.fr[perm[i]][hs[i]])
                Aj = Aj ^ term
            Aj = self.mul(alpha, Aj); tot = tot ^ self.fr[d - j][Aj]
        return tot
def rand_twist(R, d):
    n = 1 << R; tab = np.zeros(n, dtype=np.int64); z = np.arange(n)
    for deg in range(0, d + 1):
        for _ in range(6):
            S = random.sample(range(R), deg); term = np.ones(n, dtype=np.int64)
            for i in S: term &= (z >> i) & 1
            tab ^= term
    return tab
def dth_diff(phi, hs):
    n = len(phi); z = np.arange(n); acc = np.zeros(n, dtype=np.int64)
    for mask in range(1 << len(hs)):
        sh = 0
        for i, h in enumerate(hs):
            if (mask >> i) & 1: sh ^= h
        acc ^= phi[z ^ sh]
    return acc

print("D2")
F8 = Field(8)
for d in range(2, 6):
    zero = nz = 0
    for trial in range(60):
        alpha = random.randrange(1, 256); phi = F8.tr[F8.mul(alpha, F8.power_e(d))] ^ rand_twist(8, d)
        hs = [random.randrange(256) for _ in range(d)]
        if trial % 3 == 0: hs[-1] = hs[0]                         # a degenerate tuple, to hit K = 0
        dd = dth_diff(phi, hs); mean = float((1 - 2 * dd).mean()); Kv = int(F8.K(alpha, [np.int64(h) for h in hs], d))
        if Kv == 0: assert abs(abs(mean) - 1) < 1e-12; zero += 1
        else: assert abs(mean) < 1e-12; nz += 1
    print(f"  GF(2^8), d = {d}, exponent {2 ** (d + 1) - 1}: 60 random (alpha, twist, directions): mean sign of the d-th difference is 0 in the {nz} cases with K != 0 and +-1 in the {zero} cases with K = 0")

print("D3")
def rand_invertible(R):
    while True:
        M = np.random.randint(0, 2, size=(R, R), dtype=np.int64); A = M.copy(); rk = 0
        for c in range(R):
            p = next((i for i in range(rk, R) if A[i, c]), None)
            if p is None: continue
            A[[rk, p]] = A[[p, rk]]
            for i in range(R):
                if i != rk and A[i, c]: A[i] ^= A[rk]
            rk += 1
        if rk == R: return M
F10 = Field(10); R = 10; n = 1024; keep = {}
for d in (2, 3):
    for trial in range(3):
        a = random.choice((4, 5, 6)); b = R - a; alpha = random.randrange(1, n); phi = F10.tr[F10.mul(alpha, F10.power_e(d))] ^ rand_twist(R, d)
        Mx = rand_invertible(R); cols = [int(sum(int(Mx[i, j]) << i for i in range(R))) for j in range(R)]; c0 = random.randrange(n)
        def lin(cs, nb):
            out = np.zeros(1 << nb, dtype=np.int64)
            for j, cv in enumerate(cs): out ^= np.where((np.arange(1 << nb) >> j) & 1, cv, 0)
            return out
        X = lin(cols[:a], a); Y = lin(cols[a:], b); Z = X[:, None] ^ Y[None, :] ^ c0
        G = (1 - 2 * phi[Z]).astype(float) / 2 ** (R / 2); sv = np.linalg.svd(G, compute_uv=False); Mval = float((sv ** 4).sum())
        # exact mean sign of the d-th difference: (u, v) in the two subspaces, further directions in the whole field
        if d == 2:
            U_, V_ = np.meshgrid(X, Y, indexing="ij"); Kv = F10.K(alpha, [U_, V_], 2)
            sign0 = 1 - 2 * (phi[0] ^ phi[U_] ^ phi[V_] ^ phi[U_ ^ V_]); rhs = float(sign0[Kv == 0].sum()) / Kv.size; prK = float((Kv == 0).mean())
            assert abs(Mval - rhs) < 1e-8
        else:
            U_, V_, H_ = np.meshgrid(X, Y, np.arange(n), indexing="ij"); Kv = F10.K(alpha, [U_, V_, H_], 3)
            s0 = phi[0] ^ phi[U_] ^ phi[V_] ^ phi[U_ ^ V_] ^ phi[H_] ^ phi[U_ ^ H_] ^ phi[V_ ^ H_] ^ phi[U_ ^ V_ ^ H_]
            rhs = float((1 - 2 * s0)[Kv == 0].sum()) / Kv.size; prK = float((Kv == 0).mean())
            assert Mval ** 2 <= rhs + 1e-8
        assert rhs <= prK + 1e-12
        print(f"  GF(2^10), d = {d}, split ({a},{b}): M = {Mval:.5f}; M^(2^(d-2)) = {Mval ** (2 ** (d - 2)):.6f} <= mean sign of the d-th difference = {rhs:.6f} <= Pr[K = 0] = {prK:.6f}   [root bound 2^(2d+1)/2^min(a,b) = {2 ** (2 * d + 1) / 2 ** min(a, b):.2f}]")
        if d == 2: keep = dict(G=G, M=Mval, a=a, b=b)

print("D4")
G = keep["G"]; Mval = keep["M"]; a = keep["a"]; b = keep["b"]; cnt = 0
for trial in range(300):
    Rk = random.randint(1, 4); cell = np.zeros((1 << a, 1 << b))
    for _ in range(Rk): cell = np.maximum(cell, np.outer(np.random.rand(1 << a) < 0.3, np.random.rand(1 << b) < 0.3))
    L = np.linalg.matrix_rank(cell)
    rows = np.random.rand(1 << a) < 0.6; colsm = np.random.rand(1 << b) < 0.6; sub = cell * np.outer(rows, colsm)
    assert np.linalg.matrix_rank(sub) <= L
    mass = sub.sum() / 2 ** R; corr = abs((sub * G).sum()) / 2 ** (R / 2)
    assert corr <= np.sqrt(mass) * (L * Mval) ** 0.25 + 1e-9; cnt += 1
print(f"  {cnt} random low-rank Boolean cells restricted to random sub-rectangles: rank does not increase, and |<cell, sign matrix>| <= sqrt(mass) (rank M)^(1/4) with M the full-split fourth moment")

print("D5")
cnt = 0
for size in range(2, 17):
    for errs in range(1, 1 << size):
        if bin(errs).count("1") % 2 == 0: continue
        lo, hi = 0, size; steps = 0
        while hi - lo > 1:
            mid = (lo + hi) // 2; par_left = bin((errs >> lo) & ((1 << (mid - lo)) - 1)).count("1") & 1; steps += 1
            if par_left: hi = mid
            else: lo = mid
        assert (errs >> lo) & 1 and steps <= ceil(log2(size)); cnt += 1
print(f"  all {cnt} odd error sets on 2..16 addresses: the search ends on an error address within ceil(log2(size)) parity probes")
for lgs in (64, 144, 400):
    s = 2.0 ** lgs; d = lgs // 4; H = s ** 0.75 / 2 ** (d - 2); b_ = H / 100; q = s ** 0.25
    print(f"  s = 2^{lgs}: d = {d}, H = {H / s ** 0.5:.2f} sqrt(s); exponent 2b + 2q - H/24 + (2d+1)/2^(d-2)*... = ({2 / 100 - 1 / 24:.4f}) H + 2 s^(1/4) = {(2 / 100 - 1 / 24) * H + 2 * q:.3e} (negative: {(2 / 100 - 1 / 24) * H + 2 * q < 0})")
