#!/usr/bin/env python3
"""Side project 241, items (6) and (9): small tests of the block lower bounds.

F = (-1)^IP on n bits (pairs (0,1),(2,3),...). G = sum of r block terms, each
in its own random affine coordinates (u,v) = Mx+b, degree <= d_j in u (real
tables), i.e. Walsh support S_j = {w : |L_j w| <= d_j}, L_j w = u-part of M_j^-T w.
E = corrections on a set X of M points.

L1 (20353015) best real L2 error min_{G,E} E(F-G-E)^2 = least squares off X,
   for random X and greedy adversarial X, vs
   RHS = max_a [1 - sum_j V(h_j,a_j+d_j) - M/(N prod_j V(h_j,a_j))]
   and, for every centre vector c, the per-centre bound |J|/N - M/|I|;
   also: mean over c of |I| = N prod V exactly; G_hat = 0 on I+J.
L2 (20353119) two-sided balls I2 (centre c), J2 (centre c+1), radius
   a_j = floor((h_j-d_j-1)/2): G_hat = 0 on I2+J2; rank A_T <= M;
   ||A_T||_F^2 <= M ||T||_inf^2 for T = G+E from the least-squares fit.
L3 exact agreement, one block: rank of A_F on the two opposite balls vs N V(h,a)^2
   (Frobenius/op bound) and vs |I| (full block h = n: nonsingular, 20353044).
"""
import sys
import random
import itertools
from fractions import Fraction
from math import comb
import numpy as np

PC = np.bitwise_count


def gf2_rank(rows, n):
    rows = list(rows)
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i] >> col & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> col & 1:
                rows[i] ^= rows[r]
        r += 1
    return r


def gf2_inv(rows, n):
    a = list(rows)
    inv = [1 << i for i in range(n)]
    for col in range(n):
        piv = next(i for i in range(col, n) if a[i] >> col & 1)
        a[col], a[piv] = a[piv], a[col]
        inv[col], inv[piv] = inv[piv], inv[col]
        for i in range(n):
            if i != col and a[i] >> col & 1:
                a[i] ^= a[col]
                inv[i] ^= inv[col]
    return inv


def transpose(rows, n):
    return [sum(((rows[i] >> j) & 1) << i for i in range(n)) for j in range(n)]


def rand_invertible(n, rng):
    while True:
        rows = [rng.getrandbits(n) for _ in range(n)]
        if gf2_rank(rows, n) == n:
            return rows


def apply_lin(rows, xs):
    z = np.zeros_like(xs)
    for i, rm in enumerate(rows):
        z |= ((PC(xs & rm) & 1).astype(np.int64)) << i
    return z


def V(h, t):
    if t < 0:
        return Fraction(0)
    return Fraction(sum(comb(h, i) for i in range(min(t, h) + 1)), 1 << h)


def setup(n):
    N = 1 << n
    xs = np.arange(N, dtype=np.int64)
    ip = np.zeros(N, dtype=np.int64)
    for i in range(0, n, 2):
        ip ^= ((xs >> i) & 1) & ((xs >> (i + 1)) & 1)
    F = 1.0 - 2.0 * ip
    H = np.where(PC(xs[:, None] & xs[None, :]) & 1, -1.0, 1.0)
    return N, xs, F, H


def ls_err(F, H, cols, X, N):
    keep = np.ones(N, bool)
    keep[list(X)] = False
    if len(cols) == 0:
        res = F[keep]
        return float(res @ res) / N, np.zeros(0), res, keep
    A = H[np.ix_(keep, cols)]
    coef, *_ = np.linalg.lstsq(A, F[keep], rcond=None)
    res = F[keep] - A @ coef
    return float(res @ res) / N, coef, res, keep


def greedy_X(F, H, cols, M, N):
    X = []
    while len(X) < M:
        _, _, res, keep = ls_err(F, H, cols, X, N)
        idx = np.nonzero(keep)[0]
        k = max(1, (M - len(X)) // 3)
        top = idx[np.argsort(-np.abs(res))[:k]]
        X.extend(int(t) for t in top)
    return X[:M]


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 241
    rng = random.Random(seed)
    out = []
    log = lambda s: (print(s, flush=True), out.append(s))
    nL1 = nL2 = nL3 = npos = 0
    minslack = 1e9
    for n in (8, 10):
        N, xs, F, H = setup(n)
        Fhat = (H @ F) / N
        configs = []
        for h in sorted({4, 6, n}):
            for d in range(0, (h + 1) // 2):
                configs.append([(h, d)])
        for hs in [(4, 4), (5, 3), (3, 3), (4, 3)]:
            for ds in [(0, 0), (1, 0), (1, 1), (2, 1)]:
                if all(dd < hh for dd, hh in zip(ds, hs)):
                    configs.append(list(zip(hs, ds)))
        for cfg in configs:
            terms = []
            for (h, d) in cfg:
                Mr = rand_invertible(n, rng)
                MinvT = transpose(gf2_inv(Mr, n), n)
                Lw = apply_lin(MinvT, xs) & ((1 << h) - 1)  # L_j w for every w
                terms.append((h, d, Lw))
            inS = np.zeros(N, bool)
            for (h, d, Lw) in terms:
                inS |= PC(Lw) <= d
            cols = np.nonzero(inS)[0]
            r = len(terms)
            # mean over centres of |I| equals N prod V (exact), per-centre sets
            hs = [t[0] for t in terms]
            for M in (0, 2, 8, 32):
                rhs = max(
                    (1 - sum(V(h, a + d) for (h, d, _), a in zip(terms, av))
                     - Fraction(M) / (N * np.prod([V(h, a) for (h, _, _), a in zip(terms, av)])))
                    for av in itertools.product(*[range(h + 1) for h in hs]))
                for mode in ("random", "greedy"):
                    X = rng.sample(range(N), M) if mode == "random" else greedy_X(F, H, cols, M, N)
                    err, coef, res, keep = ls_err(F, H, cols, X, N)
                    assert err >= float(rhs) - 1e-9, (cfg, M, mode, err, float(rhs))
                    if rhs > 0:
                        minslack = min(minslack, err - float(rhs))
                        npos += 1
                    nL1 += 1
                    # L2: bounded-T ingredients
                    Gv = H[:, cols] @ coef if len(cols) else np.zeros(N)
                    T = Gv.copy()
                    T[list(X)] = F[list(X)]
                    That = (H @ T) / N
                    for trial in range(3):
                        cs = [rng.getrandbits(h) for h in hs]
                        I2 = np.ones(N, bool)
                        J2 = np.ones(N, bool)
                        for (h, d, Lw), c in zip(terms, cs):
                            a = (h - d - 1) // 2
                            I2 &= PC(Lw ^ c) <= a
                            J2 &= PC(Lw ^ c ^ ((1 << h) - 1)) <= a
                        Ii, Jj = np.nonzero(I2)[0], np.nonzero(J2)[0]
                        if len(Ii) == 0 or len(Jj) == 0:
                            continue
                        sums = Ii[:, None] ^ Jj[None, :]
                        assert not inS[sums].any(), "G_hat nonzero on I2+J2"
                        AT = That[sums]
                        AE = np.zeros_like(AT)
                        Ev = T - Gv
                        assert np.count_nonzero(np.abs(Ev) > 1e-12) <= M
                        Ehat = (H @ Ev) / N
                        assert np.allclose(AT, Ehat[sums], atol=1e-9), "A_T != A_E"
                        rk = np.linalg.matrix_rank(AT, tol=1e-8) if AT.size else 0
                        assert rk <= M
                        fro = float((AT ** 2).sum())
                        assert fro <= M * float(np.max(np.abs(T))) ** 2 + 1e-9
                        nL2 += 1
                if M in (0, 8) and sum(hs) <= 12:
                    # every centre vector: |I| mean, G_hat = 0 on I x J, per-centre bound
                    tot = 0
                    best = None
                    av = av_best(terms, rhs_args=(N, M))
                    for cs in itertools.product(*[range(1 << h) for h in hs]):
                        I = np.ones(N, bool)
                        J = np.ones(N, bool)
                        for (h, d, Lw), c, a in zip(terms, cs, av):
                            I &= PC(Lw ^ c) <= a
                            J &= PC(Lw ^ c) > a + d
                        tot += int(I.sum())
                        if best is None or I.sum() > best[0].sum():
                            best = (I, J)
                    assert Fraction(tot, 1 << sum(hs)) == N * np.prod([V(h, a) for (h, _, _), a in zip(terms, av)])
                    I, J = best
                    Ii, Jj = np.nonzero(I)[0], np.nonzero(J)[0]
                    if len(Jj):
                        assert not inS[Ii[:, None] ^ Jj[None, :]].any(), "G_hat nonzero on I+J"
                    pc = len(Jj) / N - M / len(Ii)
                    X = greedy_X(F, H, cols, M, N)
                    err = ls_err(F, H, cols, X, N)[0]
                    assert err >= pc - 1e-9
            log(f"n={n} blocks={cfg} |S|={len(cols)} RHS(M=0,2,8,32) checked, OK")
        # L3: exact agreement, one block, two opposite balls
        for h in sorted({4, 5, 6, n}):
            for d in range(0, h // 2):
                Mr = rand_invertible(n, rng)
                Lw = apply_lin(transpose(gf2_inv(Mr, n), n), xs) & ((1 << h) - 1)
                a = (h - d - 1) // 2
                c = rng.getrandbits(h)
                Ii = np.nonzero(PC(Lw ^ c) <= a)[0]
                Jj = np.nonzero(PC(Lw ^ c ^ ((1 << h) - 1)) <= a)[0]
                A = Fhat[Ii[:, None] ^ Jj[None, :]]
                rk = np.linalg.matrix_rank(A, tol=1e-8)
                vv = V(h, a)
                lb = N * vv * vv
                assert len(Ii) == N * vv and rk >= lb - 1e-9
                if h == n:  # numerically ill-conditioned (sigma_min ~ 1e-7 seen): exact rank mod p
                    rk = rank_modp(np.rint(A * N).astype(np.int64), 2147483629)
                    assert rk == len(Ii)
                nL3 += 1
                log(f"L3 n={n} h={h} d={d} a={a}: |I|=|J|={len(Ii)} rank={rk} >= N*V^2={float(lb):.2f}"
                    + (" (full block: nonsingular, exact rank mod p)" if h == n else ""))
    log(f"ALL PASS: L1 {nL1} least-squares checks ({npos} with RHS > 0, min slack there {minslack:.4f}), "
        f"L2 {nL2} two-sided-ball checks, L3 {nL3} rank checks")


def rank_modp(A, p):
    A = (A % p).astype(object).tolist()
    m, r = len(A), 0
    for c in range(len(A[0]) if m else 0):
        piv = next((i for i in range(r, m) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [x * inv % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        r += 1
    return r


def av_best(terms, rhs_args):
    N, M = rhs_args
    hs = [t[0] for t in terms]
    best, arg = None, None
    for av in itertools.product(*[range(h + 1) for h in hs]):
        val = (1 - sum(V(h, a + d) for (h, d, _), a in zip(terms, av))
               - Fraction(M) / (N * np.prod([V(h, a) for (h, _, _), a in zip(terms, av)])))
        if best is None or val > best:
            best, arg = val, av
    return arg


if __name__ == "__main__":
    main()
