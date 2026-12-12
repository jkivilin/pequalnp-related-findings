#!/usr/bin/env python3
"""Project 222: exact checks of (a) the matrix mean bound, the projection estimate, and the cases of the rank question that have proofs.

R1  Matrix mean bound: random matrix polynomials M on m bits of entrywise degree <= m - H over GF(2), GF(3), Q:
    2 sum_y r_y |y| >= H sum_y r_y, and sum_y r_y p^|y| <= (sum r_y) p^(H-m) q^(2m-H), q = (1+p)/2.
R2  Projection estimate: random polynomials of degree <= m + l - h on (y, z), fibre sizes K_y:
    sum_{K_y>0} K_y^u p^|y| <= |W| p^(h-m) q^(2m-h), u = 1 + log2(p/q), for p in [1/3, 1].
R3  The rank question sum_z rank M(z) >= 2^H rank M(0) on random instances: H = 1 (any degree), degree 1 (any H), and
    general (l, D) with every base point (random matrices; no violation expected or found)."""
import itertools, random
from fractions import Fraction as Fr
from math import log2
random.seed(2222)

def rank_field(M, p):
    A = [[Fr(x) if p == 0 else x % p for x in row] for row in M]; n = len(A); m = len(A[0]) if A else 0; rk = 0
    for c in range(m):
        piv = next((i for i in range(rk, n) if A[i][c] != 0), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = (1 / A[rk][c]) if p == 0 else pow(A[rk][c], p - 2, p)
        for i in range(n):
            if i != rk and A[i][c] != 0:
                f = A[i][c] * inv; A[i] = [(x - f * y) if p == 0 else (x - f * y) % p for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk
def rand_matpoly(l, D, r, p, dens=0.5):
    coef = {}
    for S in range(1 << l):
        if bin(S).count("1") <= D and random.random() < dens:
            coef[S] = [[(random.randint(-2, 2) if p == 0 else random.randrange(p)) for _ in range(r)] for _ in range(r)]
    return coef
def val(coef, z, r, p):
    acc = [[0] * r for _ in range(r)]
    for S, c in coef.items():
        if S & z == S:
            for i in range(r):
                for j in range(r): acc[i][j] += c[i][j]
    return acc

cnt = 0
for trial in range(500):
    m = random.randint(2, 6); H = random.randint(0, m); r = random.randint(1, 3); p = random.choice((2, 3, 0)); coef = rand_matpoly(m, m - H, r, p)
    ranks = [rank_field(val(coef, y, r, p), p) for y in range(1 << m)]; N = sum(ranks)
    if N == 0: continue
    assert 2 * sum(rk * bin(y).count("1") for y, rk in enumerate(ranks)) >= H * N
    for pp in (Fr(1, 3), Fr(1, 2), Fr(4, 5), Fr(1)):
        q = (1 + pp) / 2; assert sum(rk * pp ** bin(y).count("1") for y, rk in enumerate(ranks)) <= N * pp ** (H - m) * q ** (2 * m - H)
    cnt += 1
print(f"R1: {cnt} random matrix polynomials (m = 2..6, sizes 1..3, GF(2), GF(3), Q): 2 sum r_y |y| >= H sum r_y and the factorial bound at four p (exact)")

cnt = 0; worst = 0.0
for trial in range(500):
    m = random.randint(1, 5); l = random.randint(1, 4); R = m + l; h = random.randint(0, R); p = random.choice((2, 3, 0)); d = R - h
    coef = {S: (random.randint(-2, 2) if p == 0 else random.randrange(p)) for S in range(1 << R) if bin(S).count("1") <= d and random.random() < 0.6}
    W = [x for x in range(1 << R) if (sum(c for S, c in coef.items() if S & x == S) % (p if p else 10 ** 9 + 7 if False else 1) if p else sum(c for S, c in coef.items() if S & x == S)) != 0] if p == 0 else [x for x in range(1 << R) if sum(c for S, c in coef.items() if S & x == S) % p != 0]
    if not W: continue
    K = {}
    for x in W: K[x & ((1 << m) - 1)] = K.get(x & ((1 << m) - 1), 0) + 1
    for pp in (1 / 3, 0.5, 0.75, 1.0):
        q = (1 + pp) / 2; u = 1 + log2(pp / q); lhs = sum(k ** u * pp ** bin(y).count("1") for y, k in K.items()); rhs = len(W) * pp ** (h - m) * q ** (2 * m - h)
        assert lhs <= rhs * (1 + 1e-9); worst = max(worst, lhs / rhs)
    cnt += 1
print(f"R2: {cnt} random polynomials (m = 1..5, l = 1..4, all h, GF(2), GF(3), Q): the projection estimate at p = 1/3, 1/2, 3/4, 1 (largest lhs/rhs {worst:.4f})")

cnt = 0; minratio = 9.9; tight = 0
for trial in range(1500):
    l = random.randint(2, 5); D = random.randint(0, l); r = random.randint(1, 3); p = random.choice((2, 3, 5, 0)); coef = rand_matpoly(l, D, r, p, dens=random.choice((0.15, 0.4, 0.8)))
    ranks = [rank_field(val(coef, z, r, p), p) for z in range(1 << l)]; tot = sum(ranks); mx = max(ranks)
    if mx == 0: continue
    assert tot >= 2 ** (l - D) * mx; minratio = min(minratio, tot / (2 ** (l - D) * mx)); tight += tot == 2 ** (l - D) * mx; cnt += 1
print(f"R3: {cnt} random matrix polynomials (l = 2..5, every degree, sizes 1..3, GF(2), GF(3), GF(5), Q): sum of ranks >= 2^(l-D) * (largest rank at any point) in all; smallest ratio {minratio:.3f}; equality in {tight}")
