#!/usr/bin/env python3
"""Self-contained (python3 -I rotate.py). Two checks.
(1) "F2-independent" is not invariant: take S0 = G in a basis of K (aligned), and S1 = phi(S0) for a K-linear
    invertible phi on K^3. Then N is the same function on corresponding points, but the F2-dependent points of
    S0 (in the planes Z = 0, Z = X, Z = Y) become F2-independent in S1. Prints the mean of N over the
    F2-independent points of S0 and of S1, for n = 5, 6, 7.
(2) Exact duality for the mean of N (n = 4, random images): with T_a the matrix of multiplication by a in the
    letter basis and Xi = {000, 100, 010, 001, 111}^n,
    sum over a != 0 of P_a = 2^-n * sum over a != 0, over xi in Xi with T_a^T xi in Xi,
                                   of (-1)^(t(xi) + t(T_a^T xi)) * 2^(-nu(xi) - nu(T_a^T xi)),
    nu = number of nonzero blocks, t = number of 111 blocks, P_a = fraction of points of S kept in S by a."""
import random, itertools
from fractions import Fraction
import numpy as np
POLY = {4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83}
def setup(n):
    q = 1 << n; N = q - 1; exp = [0] * (2 * N); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= POLY[n]
    exp[N:] = exp[:N]; log = {exp[i]: i for i in range(N)}
    fm = lambda a, E: exp[log[a] + log[E]] if (a and E) else 0
    return q, N, exp, log, fm
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
rng = random.Random(9)
print("check 1: mean N over F2-independent points, aligned image S0 versus a K-linear rotation S1 of it")
for n in [5, 6, 7]:
    q, N, exp, log, fm = setup(n); m = q - 1
    B = [exp[i] for i in range(n)]
    elt = [0] * q
    for c in range(1, q):
        low = c & -c; elt[c] = elt[c ^ low] ^ B[low.bit_length() - 1]
    S0 = [(elt[x], elt[y], elt[x & y]) for x in range(q) for y in range(q) if (x, y) != (0, 0)]
    while True:
        phi = [[rng.randrange(q) for _ in range(3)] for _ in range(3)]
        det = 0
        for p in itertools.permutations(range(3)):
            det ^= fm(fm(phi[0][p[0]], phi[1][p[1]]), phi[2][p[2]])
        if det: break
    ap = lambda s: tuple(fm(phi[r][0], s[0]) ^ fm(phi[r][1], s[1]) ^ fm(phi[r][2], s[2]) for r in range(3))
    S0set = set(S0)
    def Ncount(s): return sum(1 for j in range(N) if (fm(exp[j], s[0]), fm(exp[j], s[1]), fm(exp[j], s[2])) in S0set)
    dep = lambda s: rank([s[0], s[1], s[2]]) < 3
    pts = S0 if n <= 6 else rng.sample(S0, 3000)
    cnt = [Ncount(s) for s in pts]
    i0 = [c for s, c in zip(pts, cnt) if not dep(s)]; i1 = [c for s, c in zip(pts, cnt) if not dep(ap(s))]
    print("  n=%d: all points mean %.3f | F2-independent in S0: %d points, mean %.3f | F2-independent in S1: %d points, mean %.3f | 3*(9/8)^n = %.2f"
          % (n, sum(cnt) / len(cnt), len(i0), sum(i0) / len(i0), len(i1), sum(i1) / len(i1), 3 * 1.125 ** n), flush=True)
print("check 2: duality formula, n = 4, three random images")
n = 4; q, N, exp, log, fm = setup(n); dim = 12; m = q - 1
vm = lambda a, s: fm(a, s & m) | (fm(a, (s >> n) & m) << n) | (fm(a, s >> (2 * n)) << (2 * n))
ok = True
for trial in range(3):
    while True:
        L = [rng.randrange(1, 1 << dim) for _ in range(dim)]
        if rank(L) == dim: break
    pts = {0}
    for i in range(n): pts = {p ^ c for p in pts for c in [0] + L[3 * i: 3 * i + 3]}
    # coordinates in the letter basis: solve by elimination table
    def coords(v):                                   # brute: Gaussian elimination against L
        piv = {}
        for k, b in enumerate(L):
            w, tag = b, 1 << k
            while w:
                h = w.bit_length() - 1
                if h in piv: w ^= piv[h][0]; tag ^= piv[h][1]
                else: piv[h] = (w, tag); break
        c = 0
        while v:
            h = v.bit_length() - 1; v ^= piv[h][0]; c ^= piv[h][1]
        return c
    lhs = Fraction(0); rhs = Fraction(0)
    Xi = []
    for blocks in itertools.product([0, 1, 2, 4, 7], repeat=n):
        Xi.append(sum(b << (3 * i) for i, b in enumerate(blocks)))
    Xiset = set(Xi)
    nu = lambda x: sum(1 for i in range(n) if (x >> (3 * i)) & 7); t = lambda x: sum(1 for i in range(n) if ((x >> (3 * i)) & 7) == 7)
    for j in range(N):
        a = exp[j]
        lhs += Fraction(sum(1 for p in pts if vm(a, p) in pts), len(pts))
        cols = [coords(vm(a, L[k])) for k in range(dim)]          # column k of T_a (letter coordinates)
        def TT(x):                                               # (T_a^T x)_k = x . column_k
            return sum((bin(x & cols[k]).count("1") & 1) << k for k in range(dim))
        for x in Xi:
            y = TT(x)
            if y in Xiset: rhs += Fraction((-1) ** (t(x) + t(y)), 2 ** (nu(x) + nu(y)))
    rhs /= 2 ** n
    print("  image %d: sum of P_a over a != 0 = %s = %.4f ; dual formula = %s = %.4f ; equal: %s" % (trial, lhs, float(lhs), rhs, float(rhs), lhs == rhs), flush=True)
    ok &= (lhs == rhs)
print("DUALITY PASS" if ok else "DUALITY FAIL")
