#!/usr/bin/env python3
"""Project 237, item 8 (post 20352396): the worst-case expansion of (-1)^Q, implemented for small n (self-contained).

Characters are (-1)^(w.x) in the fixed bit basis (these are exactly the signs (-1)^Tr(bX)); B = (-1)^Tr(X^3).
 X1  For random binary quadratics Q (several ranks), n = 8..12:
       - spectrum of F = (-1)^Q: support an affine space E of codimension d = n - rank, flat modulus 2^(-(n-d)/2);
       - spectrum of B: support a coset of codimension e (e = 2 for even n, 1 for odd n);
       - on each coset C the ratio F^/B_C^ is 2^((d-e)/2) 1_E (-1)^R with R a binary quadratic (fitted exactly);
       - R in paired form: R = T mod 2 + affine, T = sum u_i v_i; the interpolant P(T) = (-1)^T on the window [l, h];
       - G_C = 2^((d-e)/2) 1_E (-1)^affine P(T) has Walsh sparsity <= 2^d sum_{j <= h-l} C(m, j) 3^j  (a = 1 terms);
       - the masks where B_C^ G_C differs from F^ all have T outside the window (a = 0 corrections);
       - translates B_C(x + k) are +-B times a character;
       - the reconstruction  sum_C sum_k g_k B_C(x + k) + corrections  equals (-1)^Q at every x.
 X2  A simpler variant (mine): interpolate (-1)^Q directly on the INPUT side, T(x) from the paired form of Q itself:
     sparsity of P(T(x)) (-1)^affine in plain characters and the number of exceptional inputs.
 X3  Exponent arithmetic: log2 of sum_{j <= n/10} C(n/2, j) 3^j, 4^j, and the Hoeffding count, per n.
 X4  Cubic phases: for random cubics c = sum_i x_i q_i(x), the statistic T(x) = #{i : x_i q_i(x) = 1}: mean, variance and
     the fraction outside a window, against Bin(n, 1/4)."""
import random
from math import comb, log2, exp, floor, ceil
import numpy as np
random.seed(2378); np.random.seed(2378)
def fwht(a):
    a = a.astype(np.float64).copy(); h = 1; n = len(a)
    while h < n:
        a = a.reshape(-1, 2, h); a = np.concatenate([a[:, 0, :] + a[:, 1, :], a[:, 0, :] - a[:, 1, :]], axis=1).reshape(-1); h *= 2
    return a
def par(x): return bin(x).count("1") & 1
def gf_tables(n):
    for low in range(1, 1 << n, 2):
        mod = (1 << n) | low
        def mul(a, b):
            r = 0
            while b:
                if b & 1: r ^= a
                b >>= 1; a <<= 1
                if a >> n: a ^= mod
            return r
        y = 2; ok = True
        for i in range(1, n + 1):
            y = mul(y, y)
            if i < n and n % i == 0 and y == 2: ok = False
        if ok and y == 2: break
    def tr(x):
        s = 0; y = x
        for _ in range(n): s ^= y; y = mul(y, y)
        return s & 1
    return np.array([tr(mul(x, mul(x, x))) for x in range(1 << n)], dtype=np.int64)
def paired_form(q, n):
    """q: 0/1 table of a function of degree <= 2.  Returns (T table, affine 0/1 table, m)."""
    N = 1 << n; pol = lambda x, y: int(q[x ^ y] ^ q[x] ^ q[y] ^ q[0]); S = [1 << i for i in range(n)]; pairs = []
    while True:
        found = None
        for i in range(len(S)):
            for j in range(i + 1, len(S)):
                if pol(S[i], S[j]): found = (i, j); break
            if found: break
        if not found: break
        a, b = S[found[0]], S[found[1]]; rest = [c for k, c in enumerate(S) if k not in found]
        S = [c ^ (a if pol(c, b) else 0) ^ (b if pol(c, a) else 0) for c in rest]; pairs.append((a, b))
    basis = [v for p in pairs for v in p] + S                      # columns of the change of basis
    # invert: coordinates of w: solve sum coord_k basis_k = w.  Row-reduce [basis | I].
    rows = [(basis[k], 1 << k) for k in range(n)]; inv_rows = [0] * n      # coordinate functional of standard bit i as combination
    # we need, for each k, the mask f_k with coord_k(w) = parity(f_k & w).  Build matrix Mx with Mx[i][k] = bit i of basis[k]; invert over GF(2).
    Mx = [[(basis[k] >> i) & 1 for k in range(n)] for i in range(n)]; aug = [Mx[i] + [1 if i == j else 0 for j in range(n)] for i in range(n)]; r = 0
    for c in range(n):
        p = next(i for i in range(r, n) if aug[i][c]); aug[r], aug[p] = aug[p], aug[r]
        for i in range(n):
            if i != r and aug[i][c]: aug[i] = [x ^ y for x, y in zip(aug[i], aug[r])]
        r += 1
    fmask = [sum(aug[k][n + i] << i for i in range(n)) for k in range(n)]    # coord_k(w) = parity(fmask[k] & w)
    ws = np.arange(N); pc = np.array([par(x) for x in range(N)], dtype=np.int64); coord = [pc[ws & fmask[k]] for k in range(n)]
    T = np.zeros(N, dtype=np.int64)
    for i in range(len(pairs)): T += coord[2 * i] * coord[2 * i + 1]
    aff = (q ^ (T & 1)).astype(np.int64); tr_ = fwht(1 - 2 * aff); assert int((np.abs(tr_) > 0.5).sum()) == 1, "remainder not affine"
    return T, aff, len(pairs)
def interp(T, l, h):
    """P(T) = (-1)^l sum_{j <= h-l} (-2)^j C(T-l, j), generalised binomial, exact floats for small sizes."""
    out = np.zeros(len(T)); 
    for idx, t in enumerate(T.tolist()):
        s = 0; c = 1
        for j in range(h - l + 1):
            s += (-2) ** j * c; c = c * (t - l - j) // (j + 1)
        out[idx] = (-1) ** l * s
    return out
def window(m, c): l = max(0, ceil(m / 4 - c)); h = min(m, floor(m / 4 + c)); return (l, h) if l <= h else (0, 0)
def quad_table(n, rank_drop):
    bits = ((np.arange(1 << n)[:, None] >> np.arange(n)[None, :]) & 1).astype(np.int64)
    while True:
        Cu = np.triu(np.random.randint(0, 2, size=(n, n)), 1)
        if rank_drop:
            for i in range(rank_drop): Cu[:, n - 1 - i] = 0; Cu[n - 1 - i, :] = 0
        q = (((bits @ Cu) * bits).sum(axis=1) + bits @ np.random.randint(0, 2, size=n) + random.randint(0, 1)) & 1
        return q
def fit_quadratic(points, values, n):
    monos = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i in range(n) for j in range(i + 1, n)]; K = len(monos); rows = []
    for w, v in zip(points, values):
        row = 0
        for k, mm in enumerate(monos):
            if w & mm == mm: row |= 1 << k
        rows.append(row | (int(v) << K))
    piv = {}
    for row in rows:
        while row & ((1 << K) - 1):
            lb = (row & -row).bit_length() - 1
            if lb >= K: break
            if lb in piv: row ^= piv[lb]
            else: piv[lb] = row; break
        else:
            assert row == 0, "ratio sign is not a quadratic"
    # back-substitute with free coefficients = 0
    coef = [0] * K
    for lb in sorted(piv, reverse=True):
        row = piv[lb]; v = (row >> K) & 1
        for k in range(lb + 1, K):
            if (row >> k) & 1: v ^= coef[k]
        coef[lb] = v
    tab = np.zeros(1 << n, dtype=np.int64); ws = np.arange(1 << n)
    for k, mm in enumerate(monos):
        if coef[k]: tab ^= ((ws & mm) == mm).astype(np.int64)
    return tab
print("X1/X2:")
for n in (8, 9, 10, 11, 12):
    N = 1 << n; B = 1 - 2 * gf_tables(n); Bh = fwht(B) / N; C0 = np.abs(Bh) > 1e-12; e = n - int(round(log2(C0.sum()))); assert abs(abs(Bh[C0]).min() - 2 ** (-(n - e) / 2)) < 1e-12 and e == (2 if n % 2 == 0 else 1)
    ws = np.arange(N); pc = np.array([par(x) for x in range(N)], dtype=np.int64)
    for rank_drop in (0, 2):
        for cw in (1, 2):
            q = quad_table(n, rank_drop); F = 1 - 2 * q; Fh = fwht(F) / N; Emask = np.abs(Fh) > 1e-12; d = n - int(round(log2(Emask.sum()))); assert abs(np.abs(Fh[Emask]).min() - 2 ** (-(n - d) / 2)) < 1e-12 and abs(np.abs(Fh[Emask]).max() - 2 ** (-(n - d) / 2)) < 1e-12
            recon = np.zeros(N); covered = np.zeros(N, dtype=bool); n_a1 = 0; n_a0 = 0; bound_a1 = 0; allbad_outside = True; transl_ok = True; mm_used = []
            for c in range(N):
                Cm = C0[ws ^ c]                                  # support of the spectrum of B_C = B * chi_c
                if covered[Cm].any(): continue
                covered |= Cm; BC = B * (1 - 2 * pc[ws & c]); BCh = fwht(BC) / N; pts = np.nonzero(Cm & Emask)[0]
                if len(pts) == 0: continue
                ratio = Fh[pts] / BCh[pts]; assert np.allclose(np.abs(ratio), 2 ** ((d - e) / 2)); R = fit_quadratic(pts.tolist(), (ratio < 0).astype(int).tolist(), n)
                T, aff, m = paired_form(R, n); l, h = window(m, cw); P = interp(T, l, h); mm_used.append(m)
                inwin = (T >= l) & (T <= h); assert np.allclose(P[inwin], (1 - 2 * (T[inwin] & 1)))
                G = 2 ** ((d - e) / 2) * Emask * (1 - 2 * aff) * P; g = fwht(G) / N; nzk = np.nonzero(np.abs(g) > 1e-9)[0]; n_a1 += len(nzk); bound_a1 += 2 ** d * sum(comb(m, j) * 3 ** j for j in range(h - l + 1))
                disc = np.where(Cm, Fh - BCh * G, 0.0); bad = np.nonzero(np.abs(disc) > 1e-9)[0]; n_a0 += len(bad); allbad_outside &= bool((~inwin[bad]).all())
                for k in nzk.tolist():
                    recon += g[k] * BC[ws ^ k]
                for k in nzk[:3].tolist():
                    tr_ = fwht(BC[ws ^ k] * B); transl_ok &= int((np.abs(tr_) > 0.5).sum()) == 1
                recon += fwht(disc)                              # the a = 0 corrections, as a sum of characters
            err = float(np.abs(recon - F).max()); assert covered.all() and err < 1e-6 and allbad_outside and transl_ok and n_a1 <= bound_a1
            # X2: input-side variant
            Tq, affq, mq = paired_form(q, n); lq, hq = window(mq, cw); Pq = interp(Tq, lq, hq); Gq = (1 - 2 * affq) * Pq; spars = int((np.abs(fwht(Gq) / N) > 1e-9).sum()); exc = int((np.abs(Gq - F) > 1e-9).sum()); assert bool(((Tq < lq) | (Tq > hq))[np.abs(Gq - F) > 1e-9].all()) and spars <= sum(comb(mq, j) * 3 ** j for j in range(hq - lq + 1))
            print(f"  n = {n}, d = {d}, e = {e}, window half-width {cw}: pairs m = {mm_used}; a=1 terms {n_a1} (bound {bound_a1}); a=0 corrections {n_a0}; total {n_a1 + n_a0} of 2^n = {N}; reconstruction error {err:.1e} | input-side variant: m = {mq}, characters {spars}, exceptional points {exc}, total {spars + exc}")
print("X3:")
for n in (1000, 10000):
    m = n // 2; D = n // 10; s3 = sum(comb(m, j) * 3 ** j for j in range(D + 1)); s4 = sum(comb(m, j) * 4 ** j for j in range(D + 1))
    print(f"  n = {n}: log2 sum_(j<=n/10) C(n/2, j) 3^j = {log2(s3) / n:.4f} n (distinct parities); with 4^j: {log2(s4) / n:.4f} n; post's bound 0.7 n; Hoeffding 2 exp(-2 (n/20)^2 / (n/2)) = 2^(-{(n / 100) / np.log(2) / n:.5f} n + 1); so the total is 2^(n - 0.0144 n) corrections + 2^(0.53 n + d) interpolated terms")
print("X4:")
for n in (14, 16):
    N = 1 << n; bits = ((np.arange(N)[:, None] >> np.arange(n)[None, :]) & 1).astype(np.int64); T = np.zeros(N, dtype=np.int64)
    for i in range(n - 2):
        Cu = np.triu(np.random.randint(0, 2, size=(n, n)), 1); Cu[: i + 1, :] = 0; qi = ((bits @ Cu) * bits).sum(axis=1) & 1; T += bits[:, i] * qi
    mean = T.mean(); var = T.var(); r = n - 2; frac = float((np.abs(T - r / 4) > 0.15 * n).mean()); print(f"  n = {n}: random cubic as sum of {r} terms x_i q_i: mean of T = {mean:.3f} (r/4 = {r / 4:.3f}); variance {var:.3f} (independent terms: {3 * r / 16:.3f}); fraction with |T - r/4| > 0.15 n: {frac:.4f} (binomial: {sum(comb(r, k) * 3 ** (r - k) for k in range(r + 1) if abs(k - r / 4) > 0.15 * n) / 4 ** r:.4f})")
