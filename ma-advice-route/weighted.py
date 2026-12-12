#!/usr/bin/env python3
"""Project 232, item 8 (post 20352046): exact tests of the weighted inequality (self-contained).

 W1  Step: C_Q(D) >= C_Q(A) + t C_Q(B) for random constant graded rectangular pairs, with C_Q(X) = sum Q^(a+b) Delta_ab.
 W2  sum_z t^|z| rank M(z) <= Q^H sum_z rank M(z), Q = (1+t)/2, for degree <= l - H: random M over 4 fields, l <= 5,
     t in {0, 1/5, 1/3, 1/2, 3/4, 1}; equality on products prod_{i in K} (1 - z_i) with |K| = l - H.
 W3  The application arithmetic: exponents (divided by n) of t^(-s), (1+t)^k and the ball size for n = 2^10 .. 2^60."""
import random
from fractions import Fraction as Fr
from math import log2, ceil, e as e_
random.seed(2328)
def rank_p(rows, p):
    A = [r[:] for r in rows]; rk = 0; nc = len(A[0]) if A else 0
    for c in range(nc):
        piv = next((i for i in range(rk, len(A)) if A[i][c] % p), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]; inv = pow(A[rk][c], p - 2, p); A[rk] = [(x * inv) % p for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] % p:
                f = A[i][c]; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        rk += 1
        if rk == len(A): break
    return rk
def prefix_rank(X, pg, qg, a, b, p):
    if a < 0 or b < 0: return 0
    rows = [i for i in range(len(pg)) if pg[i] <= a]; cols = [k for k in range(len(qg)) if qg[k] <= b]
    return rank_p([[X[i][k] for k in cols] for i in rows], p) if rows and cols else 0
def CQ(X, pg, qg, Q, p):
    r = lambda a, b: prefix_rank(X, pg, qg, a, b, p)
    return sum(Q ** (a + b) * (r(a, b) - r(a - 1, b) - r(a, b - 1) + r(a - 1, b - 1)) for a in range(max(pg) + 1) for b in range(max(qg) + 1))
def rand_mat(R, Cn, p, low):
    if not low: return [[random.randrange(p) for _ in range(Cn)] for _ in range(R)]
    k = random.randint(0, min(R, Cn)); U = [[random.randrange(p) for _ in range(k)] for _ in range(R)]; V = [[random.randrange(p) for _ in range(Cn)] for _ in range(k)]
    return [[sum(U[i][t] * V[t][c] for t in range(k)) % p for c in range(Cn)] for i in range(R)]
FIELDS = (2, 3, 5, 10007); TS = (Fr(0), Fr(1, 5), Fr(1, 3), Fr(1, 2), Fr(3, 4), Fr(1)); n1 = 0
for _ in range(3000):
    p = random.choice(FIELDS); R, Cn = random.randint(1, 4), random.randint(1, 4); pg = [random.randint(0, 3) for _ in range(R)]; qg = [random.randint(0, 3) for _ in range(Cn)]
    A = rand_mat(R, Cn, p, random.random() < 0.6); B = [r[:] for r in A] if random.random() < 0.2 else rand_mat(R, Cn, p, random.random() < 0.6); t = random.choice(TS); Q = (1 + t) / 2
    D = [[(A[i][c] - B[i][c]) % p for c in range(Cn)] + [B[i][c] for c in range(Cn)] for i in range(R)] + [[(-B[i][c]) % p for c in range(Cn)] + [B[i][c] for c in range(Cn)] for i in range(R)]
    assert CQ(D, pg + [g + 1 for g in pg], qg + [g + 1 for g in qg], Q, p) >= CQ(A, pg, qg, Q, p) + t * CQ(B, pg, qg, Q, p); n1 += 1
print(f"W1: C_Q(D) >= C_Q(A) + t C_Q(B) in {n1} random graded rectangular pairs (4 fields, 6 values of t)")
def evalM(coef, z, R, Cn, p):
    out = [[0] * Cn for _ in range(R)]
    for S, m in coef.items():
        if S & z == S:
            for i in range(R):
                for c in range(Cn): out[i][c] = (out[i][c] + m[i][c]) % p
    return out
n2 = 0; eq2 = 0; tight = 0
for _ in range(1200):
    p = random.choice(FIELDS); l = random.randint(1, 5); H = random.randint(0, l); kind = random.choice(("dense", "sparse", "rank1", "product"))
    if kind == "product":
        R = Cn = 1; K = random.sample(range(l), l - H); coef = {S: [[((-1) ** bin(S).count("1")) % p]] for S in range(1 << l) if all((S >> i) & 1 == 0 or i in K for i in range(l))}
    else:
        R, Cn = random.randint(1, 3), random.randint(1, 3); coef = {}
        for S in range(1 << l):
            if bin(S).count("1") <= l - H:
                if kind == "dense": coef[S] = rand_mat(R, Cn, p, False)
                elif kind == "sparse": coef[S] = [[random.randrange(p) if random.random() < 0.3 else 0 for _ in range(Cn)] for _ in range(R)]
                else:
                    u = [random.randrange(p) for _ in range(R)]; v = [random.randrange(p) for _ in range(Cn)]; coef[S] = [[u[i] * v[c] % p for c in range(Cn)] for i in range(R)]
    ranks = [rank_p(evalM(coef, z, R, Cn, p), p) for z in range(1 << l)]; tot = sum(ranks)
    for t in TS:
        Q = (1 + t) / 2; lhs = sum(t ** bin(z).count("1") * ranks[z] for z in range(1 << l)); assert lhs <= Q ** H * tot; n2 += 1; eq2 += lhs == Q ** H * tot
        if kind == "product": assert lhs == Q ** H * tot; tight += 1
print(f"W2: weighted inequality holds in {n2} (M, t) cases, l <= 5 (equality in {eq2}; all {tight} product cases are equalities)")
print("W3: exponents divided by n (C enters as + C):")
for e in (10, 20, 30, 40, 60):
    n = 2 ** e; k = n * n; R = n ** 4; s = n // ceil(log2(n)); t = s / k
    ts = s * log2(k / s) / n; one = s * log2(e_) / n; ball = s * (e * 4 - log2(s)) / n   # lower bound (R/s)^s <= C(R, s), in exact integer exponents of R = n^4
    print(f"  n = 2^{e}: log2 t^(-s) / n = {ts:.3f}; log2 (1+t)^k / n = {one:.3f}; log2 (R/s)^s / n = {ball:.3f} (a lower bound for the ball); density exponent <= (C + {ts + one - ball:.3f}) n")
