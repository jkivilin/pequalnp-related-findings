#!/usr/bin/env python3
"""Exact small checks for project 133.

D1.  Depth-2 MOD2 o MOD3 is inside the class of the question: for tests T_j = [l_j(x) = a_j mod 3],
     1 + sum_j (1 + w^(l_j - a_j) + w^(2(l_j - a_j))) over F_4 equals 1 + XOR_j T_j.  So
     "F != 0" is the complement of the XOR, with 2M + 1 characters.
D2.  The same function over F_3: (-1)^(XOR_j T_j) = (-1)^M * prod_j (1 + (l_j - a_j)^2), a product
     of M quadratics.
D3.  A character on a support of size sigma has 2^sigma monomials in the Boolean variables:
     counted for sigma <= 8 (so Corollary 4.4's sparsity does not apply to characters).
D4.  The Hamming ball is not a density list: f = [|x| != W mod 3] has density about 2/3 on the
     cube and about W/r on the ball of radius W.  Exact counts.
D5.  Monomial-type sums are closed under cubing: (sum of M literal products)^3 has at most M^3
     literal products; checked as functions on small cubes."""
import itertools, random
from math import comb
MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
W = [1, 2, 3]                                   # w^0, w^1, w^2

random.seed(1); cases = 0
for trial in range(2000):
    r = random.randint(1, 8); M = random.randint(1, 6)
    forms = [([random.randrange(3) for _ in range(r)], random.randrange(3)) for _ in range(M)]
    for x in range(1 << r):
        F = 1; xor = 0; prod3 = 1
        for c, a in forms:
            e = (sum(c[i] * ((x >> i) & 1) for i in range(r)) - a) % 3
            F ^= 1 ^ W[e] ^ W[(2 * e) % 3]
            xor ^= 1 if e == 0 else 0
            prod3 = (prod3 * (1 + e * e)) % 3
        assert F == (1 ^ xor)
        sign = prod3 if M % 2 == 0 else (-prod3) % 3
        assert sign == (1 if xor == 0 else 2)
    cases += 1
print(f"D1 / D2: {cases} random depth-2 circuits (r <= 8, M <= 6): both identities hold at every point")

for sigma in (1, 2, 4, 8):
    # multilinear coefficients of prod_i (1 + (w - 1) x_i) over F_4: coefficient of x^S is (w-1)^|S| = (w^2)^|S|, never 0
    nz = sum(1 for S in range(1 << sigma) if [1, 3, 2][bin(S).count("1") % 3])
    print(f"D3: a character on {sigma} bits has {nz} = 2^{sigma} monomials")

for r, Wd in ((30, 4), (60, 5), (120, 6)):
    ball = sum(comb(r, w) for w in range(Wd + 1))
    hit = sum(comb(r, w) for w in range(Wd + 1) if w % 3 != Wd % 3)
    cube = sum(comb(r, w) for w in range(r + 1) if w % 3 != Wd % 3) / 2 ** r
    print(f"D4: r = {r}, radius {Wd}: density of [|x| != {Wd} mod 3] on the cube {cube:.4f}, on the ball {hit / ball:.4f} (W/r = {Wd / r:.4f})")

random.seed(2); cases = 0
for trial in range(300):
    r = random.randint(2, 6); M = random.randint(1, 4)
    terms = [(random.randint(1, 3), [random.choice((None, 0, 1)) for _ in range(r)]) for _ in range(M)]   # literal products
    def val(x):
        t = 0
        for c, lits in terms:
            if all(l is None or ((x >> i) & 1) == l for i, l in enumerate(lits)): t ^= c
        return t
    cubes = {}
    for (c1, l1), (c2, l2), (c3, l3) in itertools.product(terms, repeat=3):
        lits = []; ok = True
        for a, b, c in zip(l1, l2, l3):
            s = {v for v in (a, b, c) if v is not None}
            if len(s) > 1: ok = False; break
            lits.append(s.pop() if s else None)
        if ok:
            key = tuple(lits); cubes[key] = cubes.get(key, 0) ^ MUL[MUL[c1][c2]][c3]
    for x in range(1 << r):
        v = val(x); cube3 = MUL[MUL[v][v]][v]
        s = 0
        for lits, c in cubes.items():
            if all(l is None or ((x >> i) & 1) == l for i, l in enumerate(lits)): s ^= c
        assert s == cube3 == (1 if v else 0)
    assert len(cubes) <= M ** 3; cases += 1
print(f"D5: {cases} random sums of literal products: [F != 0] = F^3 is a sum of at most M^3 literal products")
