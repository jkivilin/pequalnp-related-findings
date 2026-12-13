#!/usr/bin/env python3
"""Side project 245, script d: the full-rank bases and the code lemma on the actual determinant.

(1) Shifted-diagonal subtraction z_s = det + prod_i (S_ii + s_i): ANF degree <= m-1 for every shift s,
    and Pr_s[z_s(S) != det(S)] = 2^-m at every S (m = 3, 4, 5).
(2) Truncation base (the post's m >= 64 construction, at small m): expand det in y_i = S_ii + s_i,
    keep terms of total degree <= e. Check ANF degree <= e and, at every S,
    Pr_s[error] <= Pr[Bin(m,1/2) >= 2e+2-m] (m = 4, 5, 6; all e < m).
(3) Code lemma on n blocks of symmetric 3x3 with base (1): for every shift vector and every t x n
    check matrix M (n = 2, t = 1..3), the polynomial P_M has ANF degree <= e n + (m-e) t,
    the failure on all-full inputs averaged over (s, M) is <= 2^-t((1+eta)^n - 1), and the mean
    error is <= 2^-t((p+eta)^n - p^n).
"""
import itertools
import math
import random
from fractions import Fraction as F
import numpy as np


def pairs_of(m):
    return [(i, j) for i in range(m) for j in range(i, m)]


def anf2(a, n):
    a = a.copy()
    for v in range(n):
        a3 = a.reshape(-1, 2, 1 << v)
        a3[:, 1, :] ^= a3[:, 0, :]
    return a


def popcounts(n):
    return np.array([bin(i).count('1') for i in range(1 << n)], dtype=np.uint8)


def degree(coef, pc):
    nz = coef != 0
    return int(pc[nz].max()) if nz.any() else -1


def involutions(m):
    out = []

    def rec(rem, cur):
        if not rem:
            out.append(tuple(cur))
            return
        i = rem[0]
        rest = rem[1:]
        rec(rest, cur + [(i, i)])
        for t, j in enumerate(rest):
            rec(rest[:t] + rest[t + 1:], cur + [(i, j)])
    rec(list(range(m)), [])
    return out


def var_arrays(m):
    n = m * (m + 1) // 2
    X = np.arange(1 << n, dtype=np.uint32)
    P = pairs_of(m)
    V = {p: ((X >> np.uint32(v)) & np.uint32(1)).astype(np.uint8) for v, p in enumerate(P)}
    return n, V


def det_array(m, V, inv):
    N = len(next(iter(V.values())))
    d = np.zeros(N, dtype=np.uint8)
    for s in inv:
        t = np.ones(N, dtype=np.uint8)
        for (i, j) in s:
            t &= V[(i, j)]
        d ^= t
    return d


def part1(results):
    for m in (3, 4, 5):
        n, V = var_arrays(m)
        inv = involutions(m)
        det = det_array(m, V, inv)
        pc = popcounts(n)
        N = 1 << n
        errcount = np.zeros(N, dtype=np.int32)
        degs = set()
        for s in range(1 << m):
            prod = np.ones(N, dtype=np.uint8)
            for i in range(m):
                prod &= V[(i, i)] ^ np.uint8((s >> i) & 1)
            z = det ^ prod
            degs.add(degree(anf2(z, n), pc))
            errcount += (z != det)
        ok = max(degs) <= m - 1 and bool((errcount == 1).all())
        results.append((f"(1) shifted-diagonal base m={m}", ok))
        print(f"(1) m={m}: ANF degrees of z_s over all {1 << m} shifts: {sorted(degs)} (<= m-1={m-1}); "
              f"error count per S over shifts: min {errcount.min()}, max {errcount.max()} (want 1 = 2^m * 2^-m)")


def part2(results):
    for m in (4, 5, 6):
        n, V = var_arrays(m)
        N = 1 << n
        inv = involutions(m)
        det = det_array(m, V, inv)
        pc = popcounts(n)
        for e in range((m + 1) // 2, m):
            thr = 2 * e + 2 - m
            bound = F(sum(math.comb(m, i) for i in range(thr, m + 1)), 2 ** m)
            errcount = np.zeros(N, dtype=np.int32)
            maxdeg = -1
            rng = random.Random(1000 * m + e)
            deg_shifts = set(range(1 << m)) if m <= 5 else set(rng.sample(range(1 << m), 12))
            for s in range(1 << m):
                sb = [(s >> i) & 1 for i in range(m)]
                y = {i: V[(i, i)] ^ np.uint8(sb[i]) for i in range(m)}
                z = np.zeros(N, dtype=np.uint8)
                for sig in inv:
                    fixed = [i for (i, j) in sig if i == j]
                    edges = [(i, j) for (i, j) in sig if i != j]
                    c = len(edges)
                    off = np.ones(N, dtype=np.uint8)
                    for ed in edges:
                        off &= V[ed]
                    A = [i for i in fixed if sb[i] == 0]     # forced into F'
                    Bf = [i for i in fixed if sb[i] == 1]    # free
                    ell = e - c - len(A)
                    if ell < 0:
                        continue
                    base = off.copy()
                    for i in A:
                        base &= y[i]
                    w = np.zeros(N, dtype=np.uint8)
                    for i in Bf:
                        w += y[i]
                    # sum_{T subset Bf, |T| <= ell} prod_T y  =  sum_{i<=ell} C(w,i) mod 2
                    tab = np.array([sum(math.comb(ww, i) for i in range(0, ell + 1)) & 1
                                    for ww in range(len(Bf) + 1)], dtype=np.uint8)
                    z ^= base & tab[w]
                errcount += (z != det)
                if s in deg_shifts:
                    maxdeg = max(maxdeg, degree(anf2(z, n), pc))
            worst = F(int(errcount.max()), 2 ** m)
            ok = maxdeg <= e and worst <= bound
            results.append((f"(2) truncation m={m} e={e}", ok))
            print(f"(2) m={m} e={e}: max ANF degree {maxdeg} (<= e; {len(deg_shifts)} shifts), "
                  f"max_S Pr_s[error] = {worst} <= Pr[Bin(m,1/2) >= {thr}] = {bound}: {worst <= bound}")


def part3(results):
    m, e = 3, 2
    nb = 6
    for nblk in (2,):
        n = nb * nblk
        N = 1 << n
        X = np.arange(N, dtype=np.uint32)
        P = pairs_of(m)
        inv = involutions(m)
        blocks = []
        for b in range(nblk):
            V = {p: ((X >> np.uint32(nb * b + v)) & np.uint32(1)).astype(np.uint8) for v, p in enumerate(P)}
            blocks.append(V)
        A = [det_array(m, V, inv) for V in blocks]
        allfull = np.ones(N, dtype=np.uint8)
        for a in A:
            allfull &= a
        pc = popcounts(n)
        p = F(7, 16)
        eta = F(1, 8)
        for t in (1, 2, 3):
            fail_sum = F(0)
            err_sum = F(0)
            maxdeg = -1
            cnt = 0
            nfull = int(allfull.sum())
            for svec in itertools.product(range(1 << m), repeat=nblk):
                q = []
                for b in range(nblk):
                    pr = np.ones(N, dtype=np.uint8)
                    for i in range(m):
                        pr &= blocks[b][(i, i)] ^ np.uint8((svec[b] >> i) & 1)
                    q.append(pr)   # q = A + z = prod (S_ii + s_i)
                for cols in itertools.product(range(1 << t), repeat=nblk):
                    PM = np.zeros(N, dtype=np.uint8)
                    for T in range(1 << nblk):
                        acc = 0
                        for b in range(nblk):
                            if (T >> b) & 1:
                                acc ^= cols[b]
                        if acc:
                            continue
                        term = np.ones(N, dtype=np.uint8)
                        for b in range(nblk):
                            term &= q[b] if (T >> b) & 1 else A[b]
                        PM ^= term
                    maxdeg = max(maxdeg, degree(anf2(PM, n), pc))
                    fail_sum += int((allfull & (PM ^ 1)).sum())
                    err_sum += int((PM ^ allfull).sum())
                    cnt += 1
            fail = fail_sum / (cnt * nfull)
            err = err_sum / (cnt * N)
            fb = F(1, 2 ** t) * ((1 + eta) ** nblk - 1)
            eb = F(1, 2 ** t) * ((p + eta) ** nblk - p ** nblk)
            ok = maxdeg <= e * nblk + (m - e) * t and fail <= fb and err <= eb
            results.append((f"(3) code lemma n={nblk} t={t}", ok))
            print(f"(3) m=3 n={nblk} t={t}: {cnt} (s,M) pairs; max ANF degree {maxdeg} (<= {e * nblk + (m - e) * t}); "
                  f"avg failure on all-full {fail} <= {fb}: {fail <= fb}; mean error {err} <= {eb}: {err <= eb}")


def main():
    results = []
    part1(results)
    part2(results)
    part3(results)
    fails = [n for n, ok in results if not ok]
    print(f"checks: {len(results) - len(fails)}/{len(results)} pass")
    for n in fails:
        print("  FAIL:", n)


if __name__ == "__main__":
    main()
