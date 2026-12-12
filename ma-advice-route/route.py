#!/usr/bin/env python3
"""Exact small checks for part 2 of project 128 (the full affine route).

R1.  The sampler row: r_j = low bit of beta*alpha^j in GF(2^l), j < N.  For every nonzero
     test vector v the bias |E (-1)^(v.r)| over (alpha, beta) is at most (N-1)/2^l.  Exhaustive.
R2.  A vector with bias <= e against every nonzero test falls in a fixed subspace of
     codimension c with probability at most 2^-c + e.  Checked on the row distribution of R1
     for random subspaces (exact probabilities).
R3.  The mask identity of post 20336295: for any table T, selector C and mask on a domain,
     average over z of Pr[C_z = T] equals Pr[mask and C = T] + Pr[not mask]/K, where C_z = C on
     the mask and z outside.  Exact on random instances.
R4.  Low bits of a random polynomial of degree k-1 over GF(2^a) at k distinct points are
     independent and uniform: exact for a = 3, k = 2, 3 (all polynomials)."""
import itertools, random
from fractions import Fraction as Fr
IRR = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}
def mk(l):
    def mul(a, b):
        r = 0
        for i in range(l):
            if (b >> i) & 1: r ^= a << i
        for i in range(2 * l - 2, l - 1, -1):
            if (r >> i) & 1: r ^= IRR[l] << (i - l)
        return r
    return mul
par = lambda v: bin(v).count("1") & 1

print("R1 / R2")
random.seed(3)
for l, N in ((4, 6), (5, 8), (6, 10)):
    mul = mk(l); rows = []
    for al in range(1 << l):
        for be in range(1 << l):
            r, p = 0, be
            for j in range(N):
                r |= (p & 1) << j; p = mul(p, al)
            rows.append(r)
    tot = len(rows); worst = 0
    for v in range(1, 1 << N):
        worst = max(worst, abs(sum(1 - 2 * par(v & r) for r in rows)))
    assert worst * (1 << l) <= (N - 1) * tot
    wsub = Fr(0)
    for trial in range(200):
        c = random.randint(1, N - 1)
        cons = [random.randrange(1, 1 << N) for _ in range(c)]
        # rank
        b = []
        for x in cons:
            for y in b:
                if x & (y & -y): x ^= y
            if x: b = [y ^ x if y & (x & -x) else y for y in b] + [x]
        if len(b) != c: continue
        pr = Fr(sum(1 for r in rows if all(par(r & x) == 0 for x in cons)), tot)
        assert pr <= Fr(1, 1 << c) + Fr(worst, tot)
        wsub = max(wsub, pr - Fr(1, 1 << c))
    print(f"  l = {l}, N = {N}: largest bias {Fr(worst, tot)} <= (N-1)/2^l = {Fr(N - 1, 1 << l)}; "
          f"subspace probability exceeds 2^-codim by at most {wsub} (<= the bias)")

print("R3")
random.seed(4); cnt = 0
for trial in range(2000):
    n = random.randint(2, 40); K = random.choice((2, 4, 8))
    T = [random.randrange(K) for _ in range(n)]; C = [random.randrange(K) for _ in range(n)]
    mask = [random.randrange(2) for _ in range(n)]
    lhs = sum(Fr(sum(1 for y in range(n) if (C[y] if mask[y] else z) == T[y]), n) for z in range(K)) / K
    rhs = Fr(sum(1 for y in range(n) if mask[y] and C[y] == T[y]), n) + Fr(sum(1 for y in range(n) if not mask[y]), n) / K
    assert lhs == rhs; cnt += 1
print(f"  {cnt} random instances: identity exact")

print("R4")
a = 3; mul = mk(a); D = 2
for k in (2, 3):
    for pts in itertools.combinations(range(1 << a), k):
        cnts = {}
        for coef in itertools.product(range(1 << a), repeat=k):
            vals = []
            for x in pts:
                v = 0
                for c in reversed(coef): v = mul(v, x) ^ c
                vals.append(v & ((1 << D) - 1))
            cnts[tuple(vals)] = cnts.get(tuple(vals), 0) + 1
        assert len(cnts) == (1 << D) ** k and len(set(cnts.values())) == 1
    print(f"  a = {a}, k = {k}: low {D} bits at any {k} distinct points are jointly uniform over all polynomials of degree < {k}")
