#!/usr/bin/env python3
"""Project 230, second script (self-contained): checks for posts 20351750 (separate bases) and 20351770.

 Z1  The radical of the polar form of Tr(X^3) over GF(2^n): dimension 2 for even n, 1 for odd n (n = 9..12).
 Z2  The label expansion of 20351770 over GF(2^10), K = GF(2^5): for random rational f, g, a K-linear map
     A(x) = alpha x + beta x^32 (also singular ones) and R(x) = b1 Tr(g1 x) + b2 Tr(g2 x) of binary rank 2,
       sum_x chi(f(x)) chi(g(A x + R x)) = 2^(-r) sum_{c, w} (-1)^(w.c) sum_x chi(f(x)) chi(g(A x + B c)) chi(lambda_w x),
     with the value-zero convention at poles on both sides (exact integers).
 Z3  Counting: log2 of the number of binary maps of the form (K-linear) + (rank <= n/2 - 2h) against n^2, and the
     rank identity rank(P^t B P - B) <= 2 rank(P - I) on random examples (n = 12)."""
import random
import numpy as np
random.seed(2302); np.random.seed(2302)
class GF:
    def __init__(self, n):
        self.n = n; self.N = 1 << n
        for low in range(1, self.N, 2):
            if self._irreducible(self.N | low): break
        g = next(c for c in range(2, self.N) if self._order_full(c))
        exp = np.zeros(2 * self.N, dtype=np.int64); log = np.zeros(self.N, dtype=np.int64); x = 1
        for i in range(self.N - 1): exp[i] = x; log[x] = i; x = self._mul(x, g)
        exp[self.N - 1:2 * self.N - 2] = exp[:self.N - 1]; self.exp, self.log = exp, log; self.xs = np.arange(self.N)
        inv = np.zeros(self.N, dtype=np.int64); inv[1:] = exp[(self.N - 1 - log[1:]) % (self.N - 1)]; self.inv = inv
        tr = np.zeros(self.N, dtype=np.int64); y = self.xs.copy()
        for _ in range(n): tr ^= y; y = self.mul(y, y)
        assert set(np.unique(tr)) == {0, 1}; self.tr = tr
    def _mul(self, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> self.n: a ^= self.mod
        return r
    def _irreducible(self, mod):
        self.mod = mod; y = 2
        for i in range(1, self.n + 1):
            y = self._mul(y, y)
            if i < self.n and self.n % i == 0 and y == 2: return False
        return y == 2
    def _order_full(self, c):
        x = 1
        for i in range(1, self.N):
            x = self._mul(x, c)
            if x == 1: return i == self.N - 1
        return False
    def mul(self, a, b):
        a = np.asarray(a, dtype=np.int64); b = np.asarray(b, dtype=np.int64); return np.where((a == 0) | (b == 0), 0, self.exp[self.log[a] + self.log[b]])
    def pw(self, a, e):
        a = np.asarray(a, dtype=np.int64); return np.where(a == 0, 0, self.exp[(self.log[a] * e) % (self.N - 1)])
    def poly(self, coeffs, x):
        acc = np.zeros_like(np.asarray(x, dtype=np.int64))
        for e, c in coeffs.items(): acc = acc ^ (self.mul(c, self.pw(x, e)) if e > 0 else np.full_like(acc, c))
        return acc
    def sign(self, num, den, x):
        """chi(num/den) with the rational function set to 0 at a pole."""
        d = self.poly(den, x); return 1 - 2 * self.tr[self.mul(self.poly(num, x), self.inv[d])]
def gf2_rank(rows):
    rows = list(rows); rk = 0
    while rows:
        p = rows.pop()
        if p == 0: continue
        rk += 1; hb = p.bit_length() - 1; rows = [r ^ p if (r >> hb) & 1 else r for r in rows]
    return rk
print("Z1")
for n in (9, 10, 11, 12):
    K = GF(n); xs = K.xs; rows = []
    for i in range(n):
        e = 1 << i; row = 0
        for j in range(n):
            y = 1 << j; row |= int(K.tr[K.mul(K.mul(e, e), y) ^ K.mul(e, K.mul(y, y))]) << j
        rows.append(row)
    rad = n - gf2_rank(rows); print(f"  n = {n}: radical of the polar form of Tr(X^3) has dimension {rad}"); assert rad == (2 if n % 2 == 0 else 1)
print("Z2")
K = GF(10); xs = K.xs; ok = True; cases = 0
def rp(deg):
    c = {e: random.randrange(K.N) for e in range(deg + 1) if random.random() < 0.7}; c[deg] = random.randrange(1, K.N); return c
for trial in range(12):
    fn, fd, gn, gd = rp(2), rp(2), rp(2), rp(3)
    alpha = random.randrange(K.N); beta = random.randrange(K.N)
    if trial % 3 == 0: beta = alpha  # A(x) = alpha (x + x^32): singular, kernel K
    Ax = K.mul(alpha, xs) ^ K.mul(beta, K.pw(xs, 32))
    b = [random.randrange(1, K.N) for _ in range(2)]; gam = random.sample(range(1, K.N), 2)
    Cx = [K.tr[K.mul(gam[k], xs)] for k in range(2)]; Rx = K.mul(b[0], Cx[0]) ^ K.mul(b[1], Cx[1])
    lhs = int((K.sign(fn, fd, xs) * K.sign(gn, gd, Ax ^ Rx)).sum()); tot = 0
    for c in range(4):
        Bc = (b[0] if c & 1 else 0) ^ (b[1] if c & 2 else 0)
        for w in range(4):
            lam = (gam[0] if w & 1 else 0) ^ (gam[1] if w & 2 else 0); sgn = (-1) ** bin(w & c).count("1")
            tot += sgn * int((K.sign(fn, fd, xs) * K.sign(gn, gd, Ax ^ Bc) * (1 - 2 * K.tr[K.mul(lam, xs)])).sum())
    ok &= tot == 4 * lhs; cases += 1
print(f"  label expansion exact in {cases} random cases (4 of them with singular A): {ok}"); assert ok
print("Z3")
n = 12; ok = True
for _ in range(200):
    Bm = np.triu(np.random.randint(0, 2, size=(n, n)), 1); Bm = Bm + Bm.T; k = random.randint(1, 5)
    Rm = (np.random.randint(0, 2, size=(n, k)) @ np.random.randint(0, 2, size=(k, n))) % 2; Pm = (np.eye(n, dtype=np.int64) + Rm) % 2
    Dm = (Pm.T @ Bm @ Pm + Bm) % 2; to_rows = lambda M: [int("".join(map(str, row)), 2) for row in M]
    ok &= gf2_rank(to_rows(Dm)) <= 2 * gf2_rank(to_rows(Rm))
print(f"  rank(P^t B P - B) <= 2 rank(P - I) in 200 random cases: {ok}"); assert ok
for n in (2 ** 10, 2 ** 14, 2 ** 20):
    from math import log2, ceil
    h = ceil(log2(n)) ** 2; rr = n / 2 - 2 * h; low = 2 * n * rr - rr * rr; print(f"  n = 2^{int(log2(n))}: h = {h}; log2 #(maps of rank <= n/2 - 2h) ~ {low / n ** 2:.3f} n^2 (all maps: n^2; the single-basis union bound of 20351750 has 1.5 n^2 per triple)")
