#!/usr/bin/env python3
"""Project 183, part D (post 20345756): exhaustive small check of the alternating-sum argument.

M = 3 blocks of N = 6 free bits (all 2^18 assignments enumerated), one configuration bit per block:
r = 2: XOR of 3 disjoint pair-products; r = 3: XOR of 2 disjoint triple-products.  Probes: random
polynomials of degree < r in all 18 bits; E = agreement with their values at zero.
H1  |E 1_E chi(config)| <= 2^(-(products per block) j / 2^r) for every character on j blocks.
H2  F(empty) >= 2^(-sigma - r p M).
H3  sum_{|T| < s} G(T) = F(empty) + sum_{|Z| >= s} kappa(Z) F(Z), G(T) = sum_{Z >= T} (-1)^(|Z|-|T|) F(Z),
    so it equals F(empty) when F vanishes on |Z| >= s; and |G(T)| <= 2^(M-|T|) 2^(-(products/2^r)(M-|T|)).
H4  Invertibility probability of a random r x r binary matrix, r = 1..8, lies in (1/4, 1/2]."""
import itertools, random
from fractions import Fraction as Fr
import numpy as np
random.seed(1833)
M, N = 3, 6; TOT = M * N; X = np.arange(1 << TOT, dtype=np.int64)
bits = [(X >> i) & 1 for i in range(TOT)]
def run(r, nprobe):
    P = N // r; cfg = np.zeros_like(X)
    for b in range(M):
        cb = np.zeros_like(X)
        for t in range(P):
            prod = np.ones_like(X)
            for i in range(r): prod &= bits[b * N + t * r + i]
            cb ^= prod
        cfg |= cb << b
    E = np.ones_like(X); sigma = 0
    for _ in range(nprobe):
        deg = random.randint(1, r - 1); q = np.zeros_like(X); top = False
        for d in range(1, deg + 1):
            for S in itertools.combinations(range(TOT), d):
                if random.random() < (3.0 / TOT if d == 1 else 4.0 / (TOT * TOT)) or (d == deg and not top):
                    prod = np.ones_like(X)
                    for i in S: prod &= bits[i]
                    q ^= prod; top = top or d == deg
        E &= 1 - q; sigma += deg                                 # q(0) = 0, so agreement means q = 0
    tally = np.bincount(cfg[E == 1], minlength=1 << M)
    Fz = [Fr(int(tally[z]), 1 << TOT) for z in range(1 << M)]
    # H1
    for chi in range(1, 1 << M):
        j = bin(chi).count("1"); Bc = sum((-1) ** bin(chi & z).count("1") * Fz[z] for z in range(1 << M))
        assert abs(Bc) <= Fr(1) * 2.0 ** (-(P * j) / 2 ** r) + 1e-15
    # H2
    assert Fz[0] >= Fr(1, 2 ** (sigma + r * 1 * M)) and Fz[0] > 0
    # H3
    for s in range(1, M + 2):
        G = {}
        for T in range(1 << M):
            G[T] = sum((-1) ** (bin(Z).count("1") - bin(T).count("1")) * Fz[Z] for Z in range(1 << M) if Z & T == T)
            t = bin(T).count("1"); assert abs(G[T]) <= 2.0 ** (M - t) * 2.0 ** (-(P / 2 ** r) * (M - t)) + 1e-15
        lhs = sum(G[T] for T in range(1 << M) if bin(T).count("1") < s)
        kap = lambda Z: sum((-1) ** (bin(Z).count("1") - bin(T).count("1")) for T in range(1 << M) if T & Z == T and bin(T).count("1") < s)
        assert lhs == Fz[0] + sum(kap(Z) * Fz[Z] for Z in range(1 << M) if bin(Z).count("1") >= s)
        assert all(kap(Z) == (1 if Z == 0 else 0) for Z in range(1 << M) if bin(Z).count("1") < s)
    return sigma, float(Fz[0]), float(Fz[(1 << M) - 1])
for r in (2, 3):
    res = [run(r, random.randint(0, 6)) for _ in range(12)]
    print(f"  r = {r}: 12 probe sets (sigma from {min(x[0] for x in res)} to {max(x[0] for x in res)}): the bias bound for all 7 characters, F(empty) >= 2^(-sigma - rpM), the alternating-sum identity for every s and the bound on every inner sum hold; "
          f"F(empty) from {min(x[1] for x in res):.2e} to {max(x[1] for x in res):.2e}; F(all blocks) from {min(x[2] for x in res):.2e} to {max(x[2] for x in res):.2e}")
print("H4")
pr = 1.0; out = []
for r in range(1, 9):
    pr *= 1 - 2.0 ** (-r); assert 0.25 < pr <= 0.5; out.append(f"{pr:.4f}")
print("  invertibility probability for r = 1..8: " + ", ".join(out) + " (expected sign 1 - 2 Pr lies in [0, 1/2))")
