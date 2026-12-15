#!/usr/bin/env python3
"""python3 -I check_claimF.py n trials. Check of Claim F (NOTES.md) for random D with D(E) = E: every quadric q
(degree <= 2, q(0) = 0) that vanishes at the points s(u), 1 <= wt(u) <= 4, vanishes on all of D(G).
Method: the quadrics vanishing at those points form the kernel of a linear system over F2; each kernel basis
vector is evaluated on every point of D(G)."""
import sys, random, itertools
import numpy as np


def rank_rows(A):
    A = A.copy() % 2; r = 0; rows, cols = A.shape; piv = []
    for c in range(cols):
        p = next((i for i in range(r, rows) if A[i, c]), None)
        if p is None: continue
        A[[r, p]] = A[[p, r]]
        for i in range(rows):
            if i != r and A[i, c]: A[i] ^= A[r]
        piv.append(c); r += 1
        if r == rows: break
    return A[:r], piv


def kernel(A):
    R, piv = rank_rows(A); cols = A.shape[1]; free = [c for c in range(cols) if c not in piv]; out = []
    for f in free:
        v = np.zeros(cols, dtype=np.int64); v[f] = 1
        for i, c in enumerate(piv): v[c] = R[i, f]
        out.append(v)
    return out


def rand_gl(m, rng):
    while True:
        A = np.array([[rng.randrange(2) for _ in range(m)] for _ in range(m)], dtype=np.int64)
        if len(rank_rows(A)[1]) == m: return A


def main():
    n = int(sys.argv[1]); trials = int(sys.argv[2]); rng = random.Random(9); m = 3 * n
    mons = [(i,) for i in range(m)] + list(itertools.combinations(range(m), 2))
    def feats(P):                      # P: (k, m) 0/1 points -> monomial values
        return np.stack([P[:, i] if len(t) == 1 else P[:, t[0]] & P[:, t[1]] for t in [mons[j] for j in range(len(mons))] for i in [t[0]]], axis=1)
    bad = 0
    for _ in range(trials):
        # D = [[A, 0], [C, N]] in block form over (x, y | z): D(E) = E
        A = rand_gl(2 * n, rng); N = rand_gl(n, rng)
        C = np.array([[rng.randrange(2) for _ in range(2 * n)] for _ in range(n)], dtype=np.int64)
        D = np.zeros((m, m), dtype=np.int64); D[:2 * n, :2 * n] = A; D[2 * n:, :2 * n] = C; D[2 * n:, 2 * n:] = N
        pts = []
        for xy in itertools.product([0, 1], repeat=2 * n):
            x = np.array(xy[:n]); y = np.array(xy[n:]); g = np.concatenate([x, y, x & y])
            pts.append(D.dot(g) % 2)
        pts = np.array(pts)                                      # all of D(G), indexed by preimage
        u = pts[:, :2 * n]; wt = u.sum(axis=1)
        ball = pts[(wt >= 1) & (wt <= 4)]
        K = kernel(feats(ball))
        F = feats(pts)
        for v in K:
            if (F.dot(v) % 2).any(): bad += 1
    print("n=%d: %d random D with D(E) = E; quadrics vanishing on the weight-1..4 points but not on D(G): %d"
          % (n, trials, bad))


if __name__ == "__main__":
    main()
