#!/usr/bin/env python3
"""Project 230 part B (post 20351819): a small exact replay of the modular lifting (self-contained).

For n = 12 bits and several (d, h): a random binary polynomial p of degree <= d (dense coefficients) composed with
a random invertible binary change of basis; coordinates (u, v) with h bits in v.
 L1  N(u) = #{v : p(u, v) = 1} mod 2^(h+1) has multilinear degree <= d (h+1) in u: all higher Moebius coefficients are 0.
 L2  The algorithm: evaluate N only on u of weight <= d (h+1), Moebius-invert there, set higher coefficients to zero,
     zeta-transform: reproduces N(u) exactly for every u (count of correct residual values).
 L3  The moment sum_x g(u) (-1)^p(x) = sum_u g(u) (2^h - 2 N(u)) for a random integer table g.
 L4  The modulus: with 2^h instead of 2^(h+1), a polynomial with p = 1 on a whole fibre gives N = 2^h = 0 (wrong);
     and the degree bound d h can fail modulo 2^(h+1) (number of cases where a coefficient of degree in (d h, d (h+1)] is nonzero).
 L5  The lifting identity XOR(b_1..b_k) = sum_{S nonempty} (-2)^(|S|-1) prod_{i in S} b_i for k <= 6 (all inputs)."""
import itertools, random
import numpy as np
random.seed(2303); np.random.seed(2303)
n = 12; total_ok = 0; total = 0
def rand_invertible(n):
    while True:
        M = np.random.randint(0, 2, size=(n, n)); A = M.copy() % 2; rk = 0
        for c in range(n):
            nz = np.nonzero(A[rk:, c])[0]
            if len(nz) == 0: break
            pr = rk + nz[0]; A[[rk, pr]] = A[[pr, rk]]; o = np.nonzero(A[:, c])[0]; o = o[o != rk]; A[o] ^= A[rk]; rk += 1
        if rk == n: return M
X = np.array([[(x >> i) & 1 for i in range(n)] for x in range(1 << n)], dtype=np.int64)
def eval_poly(monos, Y):
    acc = np.zeros(Y.shape[0], dtype=np.int64)
    for mono in monos:
        t = np.ones(Y.shape[0], dtype=np.int64)
        for i in mono: t &= Y[:, i]
        acc ^= t
    return acc
def mobius(vals, k, mod):
    a = vals.copy()
    for i in range(k):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] = (a[:, 1, :] - a[:, 0, :]) % mod; a = a.reshape(-1)
    return a
def zeta(vals, k, mod):
    a = vals.copy()
    for i in range(k):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] = (a[:, 1, :] + a[:, 0, :]) % mod; a = a.reshape(-1)
    return a
exceed = 0; pairs = 0
for d, h in ((1, 3), (2, 2), (2, 3), (3, 2), (1, 4), (2, 4)):
    k = n - h; bound = d * (h + 1); mod = 1 << (h + 1); wt = np.array([bin(u).count("1") for u in range(1 << k)])
    for trial in range(10):
        monos = [m for r in range(d + 1) for m in itertools.combinations(range(n), r) if random.random() < 0.5]
        if not any(len(m) == d for m in monos): monos.append(tuple(range(d)))
        M = rand_invertible(n); Y = (X @ M.T) % 2; pv = eval_poly(monos, Y)          # p(M x); x = u + 2^k v
        Nfull = pv.reshape(1 << h, 1 << k).sum(axis=0)                                # exact integer counts, index u
        coef = mobius(Nfull % mod, k, mod); assert (coef[wt > bound] == 0).all()     # L1
        exceed += int((coef[wt > d * h] != 0).any())
        low = np.where(wt <= bound, Nfull % mod, 0)                                   # values used by the algorithm
        c2 = mobius(low, k, mod); c2[wt > bound] = 0; rec = zeta(c2, k, mod)         # Moebius on low sets is exact: subsets of low sets are low
        good = int((rec == Nfull).sum()); total_ok += good; total += 1 << k; assert good == 1 << k   # L2 (0 <= N <= 2^h < mod)
        g = np.random.randint(-50, 51, size=1 << k); lhs = int((np.tile(g, 1 << h) * (1 - 2 * pv)).sum()); assert lhs == int((g * ((1 << h) - 2 * rec)).sum())  # L3
        pairs += 1
    print(f"d = {d}, h = {h}: degree bound d(h+1) = {bound} on {k} u-bits: L1, L2, L3 hold in 10 random cases")
print(f"L2 total: {total_ok} of {total} residual counts correct across {pairs} pairs")
print(f"L4: cases in which some coefficient of degree in (d h, d (h+1)] is nonzero modulo 2^(h+1): {exceed} of {pairs} (so the bound d h would be wrong)")
h = 3; k = n - h; pv = np.ones(1 << n, dtype=np.int64); Nfull = pv.reshape(1 << h, 1 << k).sum(axis=0)
print(f"L4: p = 1: N(u) = {int(Nfull[0])} = 2^h; modulo 2^h it reads {int(Nfull[0]) % (1 << h)}, modulo 2^(h+1) it reads {int(Nfull[0]) % (1 << (h + 1))}")
ok = all((sum(b) & 1) == sum((-2) ** (len(S) - 1) * all(b[i] for i in S) for r in range(1, kk + 1) for S in itertools.combinations(range(kk), r)) for kk in range(1, 7) for b in itertools.product((0, 1), repeat=kk))
print("L5:", ok); assert ok
from math import log2
print(f"H2(1/8) = {-(1/8) * log2(1/8) - (7/8) * log2(7/8):.4f}")
