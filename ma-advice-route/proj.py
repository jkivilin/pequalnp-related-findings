#!/usr/bin/env python3
"""Project 201 B (post 20348180): toy checks of the projection bound  sum_y K_y^u p^|y| <= |W| 2^(-h(1-u)),  u = p^(1/(2 ln 2)).

P1  g(y) = sum_v f(y, L(v)) has degree <= m - H, H = h - l + j, for random f of degree <= R - h and random affine L.
P2  For every nonempty fibre S in F_2^l (l = 3 exhaustive; l = 4 sampled), with j the first index with
    mu = 2^(j-l)|S| >= 1/4: exactly, over all affine maps L from j bits, Pr[|L^-1(S)| odd] >= 3/16 (and mu < 1/2 for j > 0).
P3  The inequality itself for random and structured W, random affine surjections, a grid of p.
P4  The numbers of the application."""
import itertools, random
from math import log, log2, floor, e
import numpy as np
random.seed(2011); np.random.seed(2011)
ALPHA = 1 / (2 * log(2))

def anf_degree(tab, nb):
    a = tab.copy() % 2
    for i in range(nb):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    idx = np.nonzero(a)[0]
    return max((bin(int(x)).count("1") for x in idx), default=-1)
def rand_poly(R, deg):
    n = 1 << R; z = np.arange(n); a = np.zeros(n, dtype=np.int64)
    pc = np.array([bin(x).count("1") for x in range(n)]); a[(pc <= deg) & (np.random.rand(n) < 0.5)] = 1
    for i in range(R):                                            # inverse Moebius = Moebius
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    return a
def rand_invertible(R):
    while True:
        Mx = np.random.randint(0, 2, size=(R, R)); A = Mx.copy(); rk = 0
        for c in range(R):
            p_ = next((i for i in range(rk, R) if A[i, c]), None)
            if p_ is None: continue
            A[[rk, p_]] = A[[p_, rk]]
            for i in range(R):
                if i != rk and A[i, c]: A[i] ^= A[rk]
            rk += 1
        if rk == R: return Mx
def apply_lin(Mx, shift, R):
    x = np.arange(1 << R); out = np.zeros(1 << R, dtype=np.int64)
    for i in range(R):
        bit = np.zeros(1 << R, dtype=np.int64)
        for jx in range(R):
            if Mx[i, jx]: bit ^= (x >> jx) & 1
        out |= bit << i
    return out ^ shift

print("P1")
cnt = 0
for trial in range(300):
    R = random.choice((7, 8)); h = random.randint(1, R - 1); m = random.randint(1, R - 1); l = R - m; j = random.randint(0, l)
    f = rand_poly(R, R - h)                                      # index = y + (z << m)
    A = [random.randrange(1 << l) for _ in range(j)]; b0 = random.randrange(1 << l)
    g = np.zeros(1 << m, dtype=np.int64)
    for v in range(1 << j):
        zz = b0
        for i in range(j):
            if (v >> i) & 1: zz ^= A[i]
        g ^= f[np.arange(1 << m) + (zz << m)]
    H = h - l + j; dg = anf_degree(g, m); assert dg <= max(m - H, -1) or (m - H >= m and dg <= m); cnt += 1
print(f"  {cnt} random cases (R = 7, 8): deg g <= m - H (g = 0 when H > m)")

print("P2")
def odd_prob(S, l, j):
    S = set(S); tot = odd = 0
    for A in itertools.product(range(1 << l), repeat=j):
        for b0 in range(1 << l):
            c = 0
            for v in range(1 << j):
                zz = b0
                for i in range(j):
                    if (v >> i) & 1: zz ^= A[i]
                c += zz in S
            tot += 1; odd += c & 1
    return odd / tot
mn = 1.0; cnt = 0
for l, sets in ((3, [s for r in range(1, 9) for s in itertools.combinations(range(8), r)]), (4, [tuple(random.sample(range(16), r)) for r in (1, 1, 2, 3, 3, 4, 5, 6, 7, 9, 12, 16)])):
    for S in sets:
        j = next(jj for jj in range(l + 1) if 2 ** (jj - l) * len(S) >= 0.25); mu = 2 ** (j - l) * len(S)
        assert j == 0 or mu < 0.5
        if l == 4 and j == 4: continue
        pr = odd_prob(S, l, j); mn = min(mn, pr); assert pr >= 3 / 16 - 1e-12; cnt += 1
print(f"  {cnt} fibres (all 255 nonempty subsets of F_2^3, sampled subsets of F_2^4): Pr[g(y) = 1] >= 3/16 exactly; the minimum found is {mn:.4f}")

print("P3")
worst = 0.0; cnt = 0; grid = [0.01, 0.05, 0.1, 0.2, 0.35, 0.5, 0.7, 0.85, 0.95, 1.0]
def check(f, R, h, tag):
    global worst, cnt
    W = np.nonzero(f)[0]
    if len(W) == 0: return
    for _ in range(4):
        m = random.randint(0, R); Mx = rand_invertible(R); img = apply_lin(Mx, random.randrange(1 << R), R)[W] & ((1 << m) - 1)
        ys, Ks = np.unique(img, return_counts=True); wt = np.array([bin(int(y)).count("1") for y in ys])
        for p in grid:
            u = p ** ALPHA; lhs = float((Ks.astype(float) ** u * p ** wt).sum()); rhs = len(W) * 2.0 ** (-h * (1 - u))
            worst = max(worst, lhs / rhs); assert lhs <= rhs * (1 + 1e-9), (tag, R, h, m, p, lhs, rhs); cnt += 1
for trial in range(400):
    R = random.choice((6, 7, 8, 9)); h = random.randint(1, R); f = rand_poly(R, R - h); check(f, R, h, "random")
for trial in range(200):                                         # structured: sums of a few random affine flats of dimension h (degree <= R - h)
    R = random.choice((7, 8, 9)); h = random.randint(1, R - 1); f = np.zeros(1 << R, dtype=np.int64)
    for _ in range(random.randint(1, 3)):
        Mx = rand_invertible(R); img = apply_lin(Mx, random.randrange(1 << R), R); f ^= ((img >> h) == 0).astype(np.int64)
    assert anf_degree(f, R) <= R - h; check(f, R, h, "flats")
print(f"  {cnt} cases (random polynomials and XORs of flats, R = 6..9, random affine surjections onto 0..R bits, 10 values of p): the inequality holds; largest LHS/RHS = {worst:.6f}")

print("P4")
for lg in (20, 40, 80, 160):
    n = 2.0 ** lg; t = floor(n / lg); h = n * n - floor(1.75 * n); p = n ** -1.2; u = p ** ALPHA; J = n ** 1.8; mq = n ** 4 - h
    ball = t * log2(e * mq / t); bigfib = 1.75 * n + u * J + t * 1.2 * lg
    print(f"  n = 2^{lg}: u h = n^{log2(u * h) / lg:.3f} (cancels); u J / n = {u * J / n:.4f}; log2(ball fibres) = {ball / n:.3f} n; log2(fibres with K >= 2^(h-J)) <= {bigfib / n:.3f} n")
print(f"  in general J = n^(1+eps) works when p = n^-beta with beta > eps/alpha and c/n + beta < 3: eps < alpha (3 - c/n); at c = 7n/4: eps < {ALPHA * 1.25:.3f}; counting alone (Markov) gives only J < 3n - c")
