#!/usr/bin/env python3
"""Project 169: arithmetic and small exact checks for post 20342625.

V1  Counting: 64 outputs of fewer than m/1024 bits give at most 2^(m/16) vectors; a fibre has at
    least 2^(15m/16) masks; an open Hamming ball of radius m/4 has at most 2^(H(1/4) m) points,
    H(1/4) = 0.8113 < 0.9375.  Exact for m = 64..4096: log2 of the ball size.
V2  The grid: whenever a(P) - a(Q) >= delta/8 (both in [-delta, delta]) some nonzero multiple g of
    delta/32 has a(Q) + delta/64 <= g <= a(P) - delta/64 (exact rationals, 200,000 random pairs
    and all pairs on a fine lattice).
V3  The new pair: its mean gap equals m (a(P) - a(Q)) / |P xor Q| (exact, random instances),
    hence is below delta/2 when |a(P) - a(Q)| < delta/8 and |P xor Q| >= m/4.
V4  Population: prod_{i=1..s} m^(i+1) = m^(s(s+3)/2); log2 H against n^2 for m = 2^n/K,
    s = ceil(log2(4r)), r = n^d.
V5  Entropy/loss: sum W <= r/2 and loss <= W/(4r) per merge give at most 1/8.
V6  Sampling: T >= 65536 n/delta^2 blocks, error delta/64: 2 exp(-T delta^2/8192) against 2^-n;
    gates O(m/n) + T 2^(n/4) poly(n) + T 2^(n/10) poly(n); bits against L."""
import math, random
from fractions import Fraction as Fr
random.seed(169)
print("V1")
for m in (64, 256, 1024, 4096):
    ball = sum(math.comb(m, i) for i in range(0, m // 4))
    print(f"  m = {m}: log2(open ball of radius m/4) = {math.log2(ball):.1f} <= 0.812 m = {0.812 * m:.1f} < 15m/16 = {15 * m / 16:.1f}")
print("V2")
def grid_ok(aP, aQ, d):
    lo = aQ + d / 64; hi = aP - d / 64
    return any(lo <= Fr(i, 32) * d <= hi for i in range(-32, 33) if i != 0)
cnt = 0
for _ in range(200000):
    d = Fr(1, random.choice((1, 2, 8, 64))); aQ = Fr(random.randint(-10 ** 6, 10 ** 6), 10 ** 6) * d
    gap = d / 8 + Fr(random.randint(0, 10 ** 6), 10 ** 6) * (d - aQ - d / 8 if d - aQ - d / 8 > 0 else 0)
    aP = aQ + gap
    if aP > d: continue
    assert grid_ok(aP, aQ, d); cnt += 1
for i in range(-256, 257):
    for j in range(i + 32, 257):
        assert grid_ok(Fr(j, 256), Fr(i, 256), Fr(1))
print(f"  {cnt} random pairs and all lattice pairs with step delta/256: a nonzero grid point with both margins exists")
print("V3")
for _ in range(2000):
    m = random.choice((8, 16, 32)); Dl = [Fr(random.randint(-100, 100), 100) for _ in range(m)]
    P = random.getrandbits(m); Q = random.getrandbits(m)
    if P == Q: continue
    aP = sum((Dl[j] for j in range(m) if (P >> j) & 1), Fr(0)) / m; aQ = sum((Dl[j] for j in range(m) if (Q >> j) & 1), Fr(0)) / m
    onlyP = [j for j in range(m) if (P >> j) & 1 and not (Q >> j) & 1]; onlyQ = [j for j in range(m) if (Q >> j) & 1 and not (P >> j) & 1]
    size = len(onlyP) + len(onlyQ); assert size == bin(P ^ Q).count("1")
    gap = (sum((Dl[j] for j in onlyP), Fr(0)) - sum((Dl[j] for j in onlyQ), Fr(0))) / size
    assert gap == m * (aP - aQ) / size
print("  2000 random instances: the gap of the new pair equals m (a(P) - a(Q)) / |P xor Q|; with the two bounds it is below (delta/8) x 4 = delta/2")
print("V4 / V5 / V6")
for (n, dd, K) in ((60, 2, 64), (200, 3, 64), (1000, 3, 64)):
    r = n ** dd; s = math.ceil(math.log2(4 * r)); logm = n - math.log2(K)
    assert sum(i + 1 for i in range(1, s + 1)) == s * (s + 3) // 2
    logH = 1 + logm * s * (s + 3) / 2
    delta = 1 / (8 * r); T = 2 ** math.ceil(math.log2(65536 * n / delta ** 2)); err = math.log(2) - T * delta ** 2 / 8192
    bits_small = math.log2(T) + n / 4 + 6 * math.log2(n)
    print(f"  n = {n}, r = n^{dd}: s = {s}; log2 H = {logH:.3e} (n log2^2 n = {n * math.log2(n) ** 2:.3e}; cutoff n^2 = {n * n}; within: {logH <= n * n}); "
          f"T = 2^{math.log2(T):.0f}; ln(error probability) <= {err:.0f} <= ln 2^-n = {-n * math.log(2):.0f}; small parts 2^{bits_small:.0f} bits against L = 2^{n}")
print(f"  loss: (r/2) x 1/(4r) = 1/8; 2/3 - 1/8 = {2 / 3 - 1 / 8:.3f} > 0; alpha <= 1/(2048 K) keeps the output below m/1024")
