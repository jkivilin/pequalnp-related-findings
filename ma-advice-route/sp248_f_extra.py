#!/usr/bin/env python3
"""Side project 248 (mine), extras for 20354785, float/exact as marked.
(a) m = 3, 4: histograms with the TRUE ANF degree of every flag [(U M V)_{IxJ} = 0] (instead of the pair
    count), the resulting nested-check prices, and the ANF degree of each threshold complement itself.
(b) m = 3..8: profile of the threshold/constant corollary bound
    Lc(lam) = 2^-lam * sum_j min(1, q_j 2^(lam c_j)) / mu  at the table prices (float): derivative at 0,
    largest value on [lam_1, 3] (lam_1 = first switch), i.e. the margin the strict-case construction can use."""
import itertools
import math

import numpy as np


def positions(m):
    return [(i, j) for j in range(m) for i in range(j + 1)]


def all_mats(m):
    pos = positions(m)
    xs = np.arange(1 << len(pos))
    Ms = np.zeros((len(xs), m, m), dtype=np.int64)
    for k, (i, j) in enumerate(pos):
        Ms[:, i, j] = (xs >> k) & 1
    return Ms


def unitri(m):
    free = [(i, j) for i in range(m) for j in range(i + 1, m)]
    for bits in range(1 << len(free)):
        U = np.eye(m, dtype=np.int64)
        for k, (i, j) in enumerate(free):
            if bits >> k & 1:
                U[i, j] = 1
        yield U


def mobius(T, nb):
    T = T.copy()
    for b in range(nb):
        T = T.reshape(T.shape[0], -1, 2, 1 << b)
        T[:, :, 1, :] ^= T[:, :, 0, :]
        T = T.reshape(T.shape[0], -1)
    return T


def gf2rank(M):
    M = [list(r) for r in M]
    r = 0
    n = len(M[0])
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c]:
                M[i] = [a ^ b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def price(hist, N):
    D = max(hist)
    u = [N - sum(c for d, c in hist.items() if d <= h) for h in range(D + 1)]
    return sum(math.log2(u[h] / u[D]) for h in range(D))


for m in (3, 4):
    Ms = all_mats(m)
    nb = m * (m + 1) // 2
    NN = 1 << nb
    pc = np.array([bin(x).count("1") for x in range(NN)])
    rk = np.array([gf2rank(M) for M in Ms])
    IJ = []
    for s in range(1, m + 1):
        for k in range(s, m + 1):
            for I in itertools.combinations(range(m), k):
                for J in itertools.combinations(range(m), m + s - k):
                    IJ.append((s, list(I), list(J), sum(1 for i in I for j in J if i <= j)))
    S = np.array([s for s, *_ in IJ])
    bound = np.array([p for *_, p in IJ])
    best_true = np.full((m + 1, NN), 10 ** 6)
    best_pair = np.full((m + 1, NN), 10 ** 6)
    nless = 0
    for U in unitri(m):
        for V in unitri(m):
            Nm = np.einsum("ab,xbc,cd->xad", U, Ms, V) % 2
            T = np.zeros((len(IJ), NN), dtype=np.uint8)
            for r, (s, I, J, _) in enumerate(IJ):
                T[r] = Nm[:, I][:, :, J].reshape(NN, -1).sum(axis=1) == 0
            A = mobius(T, nb)
            dg = np.where(A.any(axis=1), (A * pc).max(axis=1), -1)
            nless += int((dg < bound).sum())
            for s in range(1, m + 1):
                rows = S == s
                best_true[s] = np.minimum(best_true[s], np.where(T[rows] == 1, dg[rows, None], 10 ** 6).min(axis=0))
                best_pair[s] = np.minimum(best_pair[s], np.where(T[rows] == 1, bound[rows, None], 10 ** 6).min(axis=0))
    print(f"m={m}: flags with ANF degree strictly below the pair count: {nless}")
    for i in range(1, m + 1):
        s = m - i + 1
        fin = best_true[s] < 10 ** 6
        assert (fin == (rk <= m - s)).all()
        ht = dict(sorted(zip(*np.unique(best_true[s][fin], return_counts=True))))
        hp = dict(sorted(zip(*np.unique(best_pair[s][fin], return_counts=True))))
        ht = {int(k): int(v) for k, v in ht.items()}
        hp = {int(k): int(v) for k, v in hp.items()}
        comp = (rk <= m - s).astype(np.uint8)[None, :]
        dcomp = int((mobius(comp, nb) * pc).max())
        T_size = int((rk >= i).sum())
        print(f"   rank>={i}: pair-count hist {hp} price {price(hp, NN):.6f}; true-degree hist {ht} "
              f"price {price(ht, NN):.6f}; ANF degree of [rank<={i-1}] = {dcomp} "
              f"(single-flag price {dcomp * math.log2(NN / T_size):.6f})")

# ---------- (b) ----------
def markov_rank(m):
    out = [0] * (m + 1)

    def rec(j, occ, r, cnt):
        if j == m:
            out[r] += cnt
            return
        un = [i for i in range(j + 1) if i not in occ]
        no, u = len(occ), len(un)
        for k, row in enumerate(reversed(un), start=1):
            rec(j + 1, occ | {row}, r + 1, cnt * 2 ** no * 2 ** (u - k))
        rec(j + 1, occ, r, cnt * 2 ** no)

    rec(0, frozenset(), 0, 1)
    return out


claims = {
    3: ([137, 1550, 3000], [8, 29, 72]),
    4: ([15, 463, 2794, 4000], [1, 12, 28, 64]),
    5: ([1, 62, 991, 4000, 5000], [1, 2, 12, 28, 57]),
    6: ([1, 4, 159, 1714, 5000, 6000], [1, 1, 2, 11, 27, 52]),
    7: ([1, 1, 11, 323, 2617, 6000, 7000], [1, 1, 1, 3, 11, 27, 48]),
    8: ([1, 1, 1, 26, 562, 3684, 7000, 8000], [1, 1, 1, 1, 3, 11, 26, 45]),
}
for m in range(3, 9):
    rk = markov_rank(m)
    N = sum(rk)
    q = [sum(rk[i:]) / N for i in range(m + 1)]
    mu = sum(q[1:])
    c = [None] + [p / 1000 for p in claims[m][0]]
    Lc = lambda l: 2 ** -l * sum(min(1.0, q[j] * 2 ** (l * c[j])) for j in range(1, m + 1)) / mu
    d0 = math.log(2) * (sum(q[j] * c[j] for j in range(1, m + 1)) / mu - 1)
    lam1 = claims[m][1][0] / 100
    grid = [lam1 + k * (3 - lam1) / 30000 for k in range(30001)]
    vals = [Lc(l) for l in grid]
    mx = max(vals)
    print(f"m={m}: d/dlam L(0+) = {d0:.4f}; mean price per unit mass sum q_j c_j / mu = {sum(q[j]*c[j] for j in range(1, m+1))/mu:.4f}; "
          f"max of the corollary bound on [{lam1}, 3] = {mx:.6f} at lambda = {grid[vals.index(mx)]:.3f}")
