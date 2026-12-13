#!/usr/bin/env python3
"""Project 238 (posts 20352381, 20352413): exact sanity checks (self-contained).

 U1  Integer inequalities: 2g - g^2 <= 0 for integer g != 1; 2g - g^2 >= t - 3 (g - t)^2 for t in {0, 1};
     y(y-1) >= 0 and y(y-1) <= 2 (y - t)^2; and for q = 2, 3: P = 0 with g = 1 forces exactly one selected accepting
     pattern matching all queried values (brute force over small integer ranges).
 U2  The shift multiset s_j = Tr(v u^j), j < n, (v, u) in GF(2^k)^2: the exact largest bias over all nonzero w for
     (n, k) = (8, 5), (10, 6), (12, 6), against (n-1)/2^k.
 U3  e(x) = Pr_s[C(x + s) = 0] for random sparse zero sets: E e = density, Var e <= bias^2 * density (exact via Walsh).
 U4  A quadratic sign across a cut: normalised spectral norm = 2^(-r/2) with r the cross rank (n = 8, 10; numpy SVD).
 U5  Exponents: rectangular cost 2^(b - a + tau a) maximised over a <= b, a + b = n/2; theta < 1 - tau/4 for
     tau = 3, log2 7, 2.371339, 9/4; the index and time budgets for n = 2^10, 2^14, 2^20."""
import itertools, random
from math import log2, ceil, floor
import numpy as np
random.seed(238); np.random.seed(238)
R = range(-6, 8)
ok = all(2 * g - g * g <= 0 for g in R if g != 1) and all(2 * g - g * g >= t - 3 * (g - t) ** 2 for g in R for t in (0, 1)) and all(y * (y - 1) >= 0 and y * (y - 1) <= 2 * (y - t) ** 2 for y in R for t in (0, 1))
for q in (2, 3):
    pats = list(itertools.product((0, 1), repeat=q))
    for acc_n in range(1, 4):
        acc = random.sample(pats, acc_n)
        for ys in itertools.product(range(-2, 4), repeat=acc_n):
            for v in itertools.product(range(-2, 4), repeat=q):
                P = sum(y * (y - 1) for y in ys) + (sum(ys) - 1) ** 2 + sum((v[j] - sum(a[j] * y for a, y in zip(acc, ys))) ** 2 for j in range(q))
                assert P >= 0
                if P == 0: ok &= sorted(ys) == [0] * (acc_n - 1) + [1] and tuple(v) == acc[ys.index(1)]
print("U1:", ok); assert ok
def gf(k):
    for low in range(1, 1 << k, 2):
        mod = (1 << k) | low
        def mul(a, b, mod=mod):
            r = 0
            while b:
                if b & 1: r ^= a
                b >>= 1; a <<= 1
                if a >> k: a ^= mod
            return r
        y = 2; good = True
        for i in range(1, k + 1):
            y = mul(y, y)
            if i < k and k % i == 0 and y == 2: good = False
        if good and y == 2: break
    def tr(x):
        s = 0; y = x
        for _ in range(k): s ^= y; y = mul(y, y)
        return s & 1
    return mul, [tr(x) for x in range(1 << k)]
def fwht(a):
    a = a.astype(np.float64).copy(); h = 1; n = len(a)
    while h < n:
        a = a.reshape(-1, 2, h); a = np.concatenate([a[:, 0, :] + a[:, 1, :], a[:, 0, :] - a[:, 1, :]], axis=1).reshape(-1); h *= 2
    return a
for (n, k) in ((8, 5), (10, 6), (12, 6)):
    mul, tr = gf(k); K = 1 << k; counts = np.zeros(1 << n)
    for u in range(K):
        pw = [1]
        for j in range(1, n): pw.append(mul(pw[-1], u))
        for v in range(K):
            s = 0
            for j in range(n): s |= tr[mul(v, pw[j])] << j
            counts[s] += 1
    mu_hat = fwht(counts) / K ** 2; bias = float(np.abs(mu_hat[1:]).max()); print(f"U2: n = {n}, field degree {k}: {K * K} shifts; largest bias {bias:.5f} <= (n-1)/2^k = {(n - 1) / K:.5f}"); assert bias <= (n - 1) / K + 1e-12
    for dens in (0.01, 0.05):
        f = (np.random.rand(1 << n) < dens).astype(np.float64); e = fwht(fwht(f) * mu_hat) / (1 << n); assert abs(e.mean() - f.mean()) < 1e-9 and e.var() <= bias ** 2 * f.mean() + 1e-12
        print(f"    U3: zero-set density {f.mean():.4f}: E e = {e.mean():.4f}; Var e = {e.var():.3e} <= bias^2 * density = {bias ** 2 * f.mean():.3e}; fraction with e > 1/4: {float((e > 0.25).mean()):.4f} (Chebyshev {min(1.0, e.var() / (0.25 - f.mean()) ** 2):.4f})")
for n in (8, 10):
    h = n // 2; bits = ((np.arange(1 << h)[:, None] >> np.arange(h)[None, :]) & 1)
    for drop in (0, 1, 2):
        M = np.random.randint(0, 2, size=(h, h))
        if drop: M[:, :drop] = 0
        A = M.copy() % 2; rk = 0
        for c in range(h):
            nz = np.nonzero(A[rk:, c])[0]
            if len(nz) == 0: continue
            p = rk + nz[0]; A[[rk, p]] = A[[p, rk]]; o = np.nonzero(A[:, c])[0]; o = o[o != rk]; A[o] ^= A[rk]; rk += 1
            if rk == h: break
        qa = np.random.randint(0, 2, size=1 << h); qb = np.random.randint(0, 2, size=1 << h); S = (1 - 2 * ((bits @ M @ bits.T) & 1)) * (1 - 2 * qa)[:, None] * (1 - 2 * qb)[None, :]
        sn = np.linalg.svd(S, compute_uv=False)[0] / (1 << h); print(f"U4: n = {n}: cross rank {rk}: normalised spectral norm {sn:.5f} = 2^(-r/2) = {2 ** (-rk / 2):.5f}"); assert abs(sn - 2 ** (-rk / 2)) < 1e-9
print("U5:")
for tau, name in ((3.0, "schoolbook"), (log2(7), "Strassen"), (2.371339, "laser method bound quoted in the preprint"), (2.25, "9/4 (preprint 2610.30054)")):
    best = max(((0.5 - a) - a + tau * a, a) for a in [k / 1000 for k in range(0, 251)]); print(f"  tau = {tau:.4f} ({name}): max over a <= n/4 of (b - a + tau a)/n = {best[0]:.4f} at a = {best[1]:.3f} n (= tau/4 = {tau / 4:.4f}); theta < {1 - tau / 4:.4f}")
for e in (10, 14, 20):
    n = 2 ** e; m = n // 4 - e * e; k = ceil(m / 2) + e; shift_bits = 2 * k; print(f"  n = 2^{e}: m = {m}; shift index {shift_bits} bits = m + {shift_bits - m}; index budget m + {e * e}; time exponent 3n/4 + shift bits = n - {n - (3 * n // 4 + shift_bits)} (needs n - omega(log n))")
