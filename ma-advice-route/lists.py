#!/usr/bin/env python3
"""Exact checks for project 121 (deterministic tape lists).

A function f : {0,1}^r -> {0,1} is given by its truth table; its GF(2) polynomial (multilinear)
by Moebius inversion.
Part 1 (low degree; pjscruggs's list).  Every nonzero f of degree <= d is nonzero at some point
of Hamming weight <= d.  Exhaustive for r <= 4.
Part 2 (sparse polynomials; new list).  Every nonzero f with s monomials is nonzero at some
point with at most floor(log2 s) zeros.  Exhaustive for r <= 4 (all 65536 functions), random
for r = 6, 8, 10 with sparse f.
Part 3 (certificates).  If f is 1 on a whole subcube of codimension <= D then every
(r, D)-universal set contains a point where f = 1; checked on a universal set found by greedy
search for small (r, D), against all subcubes."""
import itertools, random
from math import comb, log2

def anf(tt, r):
    a = list(tt)
    for i in range(r):
        for x in range(1 << r):
            if x >> i & 1: a[x] ^= a[x ^ (1 << i)]
    return a                      # a[S] = coefficient of monomial S

def ev(mons, x):                  # mons: list of monomial bitmasks
    return sum(1 for m in mons if m & x == m) & 1

cnt1 = cnt2 = 0
for r in (1, 2, 3, 4):
    full = (1 << r) - 1
    for f in range(1, 1 << (1 << r)):
        tt = [(f >> x) & 1 for x in range(1 << r)]
        a = anf(tt, r)
        mons = [S for S in range(1 << r) if a[S]]
        deg = max(bin(S).count("1") for S in mons)
        assert any(tt[x] for x in range(1 << r) if bin(x).count("1") <= deg); cnt1 += 1
        z = int(log2(len(mons)))
        assert any(tt[x] for x in range(1 << r) if r - bin(x).count("1") <= z), (r, f); cnt2 += 1
print(f"part 1: every nonzero function on r <= 4 bits is nonzero at weight <= its degree ({cnt1} functions)")
print(f"part 2: ... and at a point with <= floor(log2 sparsity) zeros ({cnt2} functions)")
random.seed(6); cnt = 0
for r in (6, 8, 10):
    for _ in range(400):
        s = random.choice([1, 2, 3, 5, 8, 13])
        mons = list({random.getrandbits(r) for _ in range(s)})
        z = int(log2(len(mons)))
        pts = [((1 << r) - 1) ^ sum(1 << i for i in zs)
               for k in range(z + 1) for zs in itertools.combinations(range(r), k)]
        if any(ev(mons, x) for x in range(1 << r)):
            assert any(ev(mons, x) for x in pts); cnt += 1
print(f"part 2: {cnt} random sparse polynomials on 6, 8, 10 bits: nonzero somewhere with <= log2(s) zeros")
for r, s in ((1000, 1000), (10 ** 6, 10 ** 6)):
    z = int(log2(s + 1)); size = sum(comb(r, i) for i in range(z + 1))
    print(f"        list size for r = {r} coins, sparsity {s}: 2^{log2(size):.1f}")

def universal(r, D):
    """greedy (r, D)-universal set: every D positions see all 2^D patterns."""
    need = {(pos, pat) for pos in itertools.combinations(range(r), D) for pat in range(1 << D)}
    H = []
    while need:
        best = max(range(1 << r), key=lambda x: sum(
            1 for (pos, pat) in need if all(((x >> p) & 1) == ((pat >> j) & 1) for j, p in enumerate(pos))))
        H.append(best)
        need = {(pos, pat) for (pos, pat) in need
                if not all(((best >> p) & 1) == ((pat >> j) & 1) for j, p in enumerate(pos))}
    return H
for r, D in ((5, 2), (6, 2), (6, 3), (7, 3)):
    H = universal(r, D)
    for k in range(D + 1):                                   # every subcube of codimension <= D
        for pos in itertools.combinations(range(r), k):
            for pat in range(1 << k):
                assert any(all(((x >> p) & 1) == ((pat >> j) & 1) for j, p in enumerate(pos)) for x in H)
    print(f"part 3: r = {r}, D = {D}: a universal set of {len(H)} points (of {1 << r}) meets every "
          f"subcube of codimension <= {D}")
