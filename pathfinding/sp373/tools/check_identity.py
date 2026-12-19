#!/usr/bin/env python3
"""Project 373. Finite checks of statements in "A 2^o(n) time algorithm for 3-SAT" (paper.pdf in
anthropics/formal-math/eth). Own code; exact integer arithmetic. Run: python3 -I check_identity.py

(1) Eight-square identity (12): for all x, y, u, v in {0,1}^3,
      2 [x = v][y = u] = [x^y^u^v = 0] ( s(x,y) s(v,u) + s(x,u) s(v,y) ),
    s(p,q) = (-1)^phi(p,q), phi(p,q) = sum_{k<=k'} p_k q_k' + q1 p2 p3 + p1 q2 p3 + p1 p2 q3.
(2) (17): the row term R = [x^y^u^v=0] s(x,y) s(v,u) equals sum over theta in {0,1}^3 of
      [x^y = theta] s(x,y) * [u^v = theta] s(v,u)            (3 bits, rows (x,y) | (u,v)).
    (18): the column term C = [x^y^u^v=0] s(x,u) s(v,y) equals sum over theta in {0,1}^6 of
      [x = t1][y = t2] * [t1^t2^u^v = 0] s(t1,u) s(v,t2)     (6 bits, rows (x,y) | (u,v)).
(3) Exact ranks over Q of R, C and D = 2[x=v][y=u] as 64 x 64 matrices, row-wise ((x,y) against
    (u,v)) and column-wise ((x,u) against (y,v)). A function that factors through c bits has
    rank at most 2^c, so these are lower bounds on the bit costs.
(4) Lemma 2(a) for t = 2 on 200000 random points: A0 + A1 + A2 = 4 [x=v][y=u] with
    A_i = sum over sets Q of i blocks of prod_{s in Q} C(block s) prod_{s not in Q} R(block s).
(5) The recurrences: (9) e_0 = 1, e_l = (11/12 + 2/K_{l-1}) e_{l-1} + 5/K_{l-1}, K_0 = 64,
    K_l = 9 K_{l-1}^16: e_1 and the bound e_l <= 1.12 (11/12)^l for l <= 3; and (37).
"""
from fractions import Fraction
from itertools import product
import random

B3 = list(product((0, 1), repeat=3))

def phi(p, q):
    s = sum(p[k] * q[k2] for k in range(3) for k2 in range(k, 3))
    return (s + q[0] * p[1] * p[2] + p[0] * q[1] * p[2] + p[0] * p[1] * q[2]) % 2

def sg(p, q):
    return -1 if phi(p, q) else 1

def xor(*vs):
    return tuple(sum(c) % 2 for c in zip(*vs))

Z3 = (0, 0, 0)
def Rt(x, y, u, v):
    return sg(x, y) * sg(v, u) if xor(x, y, u, v) == Z3 else 0
def Ct(x, y, u, v):
    return sg(x, u) * sg(v, y) if xor(x, y, u, v) == Z3 else 0

# (1)
n = 0
for x in B3:
    for y in B3:
        for u in B3:
            for v in B3:
                lhs = 2 if (x == v and y == u) else 0
                assert lhs == Rt(x, y, u, v) + Ct(x, y, u, v), (x, y, u, v)
                n += 1
print("(1) eight-square identity (12): holds at all", n, "settings")

# (2)
for x in B3:
    for y in B3:
        for u in B3:
            for v in B3:
                s17 = sum((sg(x, y) if xor(x, y) == th else 0) * (sg(v, u) if xor(u, v) == th else 0)
                          for th in B3)
                assert s17 == Rt(x, y, u, v)
                s18 = 0
                for t1 in B3:
                    if t1 != x:
                        continue
                    for t2 in B3:
                        if t2 != y:
                            continue
                        s18 += (sg(t1, u) * sg(v, t2)) if xor(t1, t2, u, v) == Z3 else 0
                assert s18 == Ct(x, y, u, v)
print("(2) factorizations (17) through 3 bits and (18) through 6 bits: hold at all 4096 settings")

# (3) exact rank over Q by fraction-free elimination modulo a large prime (entries are small
# integers; a rank computed mod p is a lower bound for the rational rank and equals it unless p
# divides a minor; two primes are used and must agree)
def rank_mod(M, p):
    M = [[a % p for a in row] for row in M]
    r = 0; rows = len(M); cols = len(M[0])
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [a * inv % p for a in M[r]]
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r

def mat(fn, rowwise):
    idx = [(a, b) for a in B3 for b in B3]
    if rowwise:      # rows (x, y), columns (u, v)
        return [[fn(x, y, u, v) for (u, v) in idx] for (x, y) in idx]
    return [[fn(x, y, u, v) for (y, v) in idx] for (x, u) in idx]   # rows (x, u), columns (y, v)

Dt = lambda x, y, u, v: 2 if (x == v and y == u) else 0
for name, fn in (("R (row choice)", Rt), ("C (column choice)", Ct), ("D = 2[x=v][y=u]", Dt)):
    out = []
    for rw in (True, False):
        r1 = rank_mod(mat(fn, rw), 1000003); r2 = rank_mod(mat(fn, rw), 998244353)
        assert r1 == r2
        out.append(r1)
    print(f"(3) rank of {name}: row-wise {out[0]}, column-wise {out[1]}")
    if name.startswith("R"): assert out == [8, 64]
    if name.startswith("C"): assert out == [64, 8]
    if name.startswith("D"): assert out == [64, 64]

# (4)
rng = random.Random(373)
def blocks(s):
    return (s[0:3], s[3:6])
cnt = 0
for _ in range(200000):
    if rng.random() < 0.5:        # force many agreeing points, otherwise almost all are 0 = 0
        x = tuple(rng.randint(0, 1) for _ in range(6)); y = tuple(rng.randint(0, 1) for _ in range(6))
        v = x if rng.random() < 0.7 else tuple(rng.randint(0, 1) for _ in range(6))
        u = y if rng.random() < 0.7 else tuple(rng.randint(0, 1) for _ in range(6))
    else:
        x, y, u, v = (tuple(rng.randint(0, 1) for _ in range(6)) for _ in range(4))
    r = [Rt(a, b, c, d) for a, b, c, d in zip(blocks(x), blocks(y), blocks(u), blocks(v))]
    c_ = [Ct(a, b, c, d) for a, b, c, d in zip(blocks(x), blocks(y), blocks(u), blocks(v))]
    A0 = r[0] * r[1]; A1 = c_[0] * r[1] + r[0] * c_[1]; A2 = c_[0] * c_[1]
    assert A0 + A1 + A2 == (4 if (x == v and y == u) else 0)
    cnt += 1
print("(4) Lemma 2(a) for t = 2: A0 + A1 + A2 = 4[x=v][y=u] on", cnt, "random points")

# (5)  K_l = 9 K_{l-1}^16 is astronomically large from l = 4 on, so the exact recurrence is
# run for l <= 3 only; for l >= 4 the terms 2/K and 5/K are below 2^-20000 and the bound
# follows from e_3 and the ratio 11/12 (by hand; noted in NOTES).
K = 64; e = Fraction(1)
for l in range(1, 4):
    e = (Fraction(11, 12) + Fraction(2, K)) * e + Fraction(5, K)
    if l == 1:
        print("(5) e_1 =", float(e), "(paper: about 1.03)")
        assert abs(float(e) - (11 / 12 + 7 / 64)) < 1e-12
    assert e <= Fraction(112, 100) * Fraction(11, 12) ** l, l
    print("(5) e_%d = %.6f <= 1.12 (11/12)^%d = %.6f" % (l, float(e), l, 1.12 * (11 / 12) ** l))
    K = 9 * K ** 16
print("(5) K_3 has", K.bit_length(), "bits")
# Proposition 3 units: e' = (rho + 2/K) e + 2/K from (K, 1/2)
assert Fraction(1, 2) + Fraction(1, 144) + Fraction(24, 144) == Fraction(97, 144)
assert Fraction(1, 144) + Fraction(24, 144) == Fraction(25, 144)
print("(5) arithmetic of (37): 1/2 + 1/144 + 1/6 = 97/144 and 1/144 + 1/6 = 25/144")
print("ALL OK")
