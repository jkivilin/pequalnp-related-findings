#!/usr/bin/env python3
"""Project 227 (post 20351593): exact checks for the triple-graph example.

G1  For n = 1..4 triples: the largest d such that NO nonzero GF(2) polynomial of degree <= d is supported inside
    Gamma^n (Gamma = {(x, y, xy)}), by linear algebra over GF(2); expected 2n - 1, with degree 2n attained.
G2  After the substitution z_i -> z_i + x_i y_i the set is a subcube of codimension n (degree n indicator).
G3  A coarser cover: for a random invertible linear map L mixing all 3n bits, the error set L^-1(Gamma^n) lies inside
    {q_1 = q_2 = 0} for the two quadrics q_i = z_i + x_i y_i composed with L: a polynomial of degree 4 and density 1/4.
G4  The derivative-chain constants for a cover of density 2^-m and degree m - 1 + D: prod_(i<m)(1 - 2^-i) and the
    resulting bound 2^-m + 1/8; the seed length of Theorem 4.3 at D = n^(2/5)."""
import itertools, random
from math import log2
random.seed(227)

def rank_rows(rows):
    basis = {}; r = 0
    for v in rows:
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; r += 1; break
    return r
print("G1")
for n in (1, 2, 3, 4):
    N = 3 * n; gamma = set()
    for x in range(1 << N):
        if all(((x >> (3 * i + 2)) & 1) == (((x >> (3 * i)) & 1) & ((x >> (3 * i + 1)) & 1)) for i in range(n)): gamma.add(x)
    outside = [x for x in range(1 << N) if x not in gamma]; res = {}
    for d in (2 * n - 1, 2 * n):
        monos = [m for m in range(1 << N) if bin(m).count("1") <= d]; idx = {m: i for i, m in enumerate(monos)}
        # constraint at each outside point x: sum over monomials m subset of x of coefficient = 0
        rows = []
        for x in outside:
            v = 0; sub = x
            while True:
                if sub in idx: v |= 1 << idx[sub]
                if sub == 0: break
                sub = (sub - 1) & x
            rows.append(v)
        res[d] = len(monos) - rank_rows(rows)
    print(f"  n = {n}: dimension of the space of polynomials supported in Gamma^n: degree <= {2 * n - 1}: {res[2 * n - 1]}; degree <= {2 * n}: {res[2 * n]}  (|Gamma^n| = {len(gamma)} = 2^{2 * n}, density 2^-{n})")
    assert res[2 * n - 1] == 0 and res[2 * n] >= 1

print("G2")
n = 3; N = 9; ok = True
for x in range(1 << N):
    inG = all(((x >> (3 * i + 2)) & 1) == (((x >> (3 * i)) & 1) & ((x >> (3 * i + 1)) & 1)) for i in range(n))
    y = x
    for i in range(n): y ^= (((x >> (3 * i)) & 1) & ((x >> (3 * i + 1)) & 1)) << (3 * i + 2)
    ok &= inG == all(((y >> (3 * i + 2)) & 1) == 0 for i in range(n))
print(f"  n = 3: z_i -> z_i + x_i y_i maps Gamma^n exactly onto the subcube z = 0: {ok}")

print("G3")
n = 4; N = 12; cnt = 0
for trial in range(20):
    while True:
        Lrows = [random.randrange(1, 1 << N) for _ in range(N)]
        if rank_rows(list(Lrows)) == N: break
    def Lmap(w): return sum((bin(w & Lrows[i]).count("1") & 1) << i for i in range(N))
    inE = 0; inW = 0; sub = True
    for w in range(1 << N):
        u = Lmap(w); q = [((u >> (3 * i + 2)) & 1) ^ (((u >> (3 * i)) & 1) & ((u >> (3 * i + 1)) & 1)) for i in range(n)]
        e = not any(q); wv = (q[0] == 0 and q[1] == 0); inE += e; inW += wv; sub &= (not e) or wv
    assert sub and inW * 4 == 1 << N and inE == 1 << (N - n); cnt += 1
print(f"  n = 4, {cnt} random invertible linear maps on 12 bits: the error set has density 2^-n and lies inside {{q_1 = q_2 = 0}}, a degree-4 nonzero set of density exactly 1/4")

print("G4")
for m in (2, 3, 5, 10, 50):
    prod = 1.0
    for i in range(1, m): prod *= 1 - 2.0 ** -i
    print(f"  m = {m}: prod_(i<m)(1 - 2^-i) = {prod:.4f} >= 1/4; with degree-D sign error 1/32: discrepancy <= {1 / 32 / prod:.4f} <= 1/8; mass on the cover <= 2^-{m} + 1/8 = {2.0 ** -m + 0.125:.4f} < 1/2")
for lg in (20, 40, 80):
    n = 2.0 ** lg; D = n ** 0.4; seed = D * D * (3 * lg) ** 2 * 7
    print(f"  n = 2^{lg}, D = n^(2/5), width n^3, eps = 1/64: D^2 log2^2(R) log2(1/eps) = {seed / n:.3e} n (before the hidden polylog factor)")
