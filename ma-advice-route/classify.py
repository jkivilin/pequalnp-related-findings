#!/usr/bin/env python3
"""Project 162: arithmetic and small numerical checks for post 20341265.

C1  Hoeffding numbers: the comparison error e^(-200) against delta/4; the majority of
    100n + 1 copies against 2^(-n); the sampling bound 4 2^(n+1) e^(-2n); repeats; the
    final gap 3 delta + 1/16.
C2  Amplification with scaled-down delta (1/4 and 1/8) and M = 64: for adversarial p_l
    within (1 - delta)/2 of T_l, the average over l of the majority polynomial of
    (p_l + 1/2)/2 stays within 4/M of F (worst case over a grid of F and over the extreme
    choices of p_l; binomial tails computed with scipy).
C3  The degree: k just above 32 delta^(-2) ln M at delta = 1/1024, and the smallest n with
    k (n + 1) + log2 M <= n^2 (so that the product test is an N-bit program), for
    r = n^(2c).
C4  Hashing: atom bound n^c/p < n^(-6) for p > n^(c+6); the small-sample classifier's false
    positive rate b (n^(-6) + 1/(8b) + 1/p) for b <= n/16.
C5  (mine) Arbitrary labels at size 1024n: for a fixed test, a uniformly random split of
    2048n items into two halves has a gap of at least 1/10 with probability at most
    2 exp(-5.12 n) (Hoeffding for sampling without replacement); times 2^(n+1) tests."""
import math
from scipy.stats import binom
print("C1")
d = 1 / 1024
print(f"  exp(-200) = {math.exp(-200):.2e} < delta/4 = {d / 4:.2e}")
for n in (10, 100, 1000):
    lmaj = -2 * (100 * n + 1) * (1 / 6) ** 2 / math.log(2); samp = math.log(4) + (n + 1) * math.log(2) - 2 * n
    print(f"  n = {n}: majority of 100n+1 copies fails with probability <= exp(-(100n+1)/18) = 2^({lmaj:.0f}) <= 2^(-{n}): {lmaj <= -n}; "
          f"sampling: ln(4 2^(n+1) e^(-2n)) = {samp:.1f}; repeats <= (1024n)^2 n^(-6) = {(1024 * n) ** 2 * n ** -6.0:.2e}")
print(f"  final gap 3 delta + 1/16 = {3 * d + 1 / 16:.5f} < 1/10")
print("C2")
for delta in (0.25, 0.125):
    M = 64; k = math.ceil(32 * delta ** -2 * math.log(M)); k += (k % 2 == 0)
    G = lambda q: 1 - binom.cdf(k // 2, k, q)
    worst = 0.0
    for j in range(0, 20 * M + 1):
        F = j / (20 * M)
        for mode in (0, 1):                      # adversary pushes every p_l as low (0) or as high (1) as allowed
            tot = 0.0
            for l in range(1, M + 1):
                if F >= l / M + 1 / M: Tlo, Thi = 1 - delta / 4, 1.0
                elif F <= l / M - 1 / M: Tlo, Thi = 0.0, delta / 4
                else: Tlo, Thi = 0.0, 1.0
                T = Tlo if mode == 0 else Thi
                p = T - (1 - delta) / 2 if mode == 0 else T + (1 - delta) / 2
                tot += G(min(1.0, max(0.0, (p + 0.5) / 2)))
            worst = max(worst, abs(tot / M - F))
    print(f"  delta = {delta}, M = {M}, degree k = {k}: worst |average - F| = {worst:.4f} <= 4/M = {4 / M:.4f}: {worst <= 4 / M}")
print("C3")
for c in (1, 3):
    for n in (10 ** 6, 10 ** 9, 10 ** 10, 10 ** 11):
        r = n ** (2 * c); M = 64 * r; k = math.ceil(32 * 1024 ** 2 * math.log(M)); k += (k % 2 == 0)
        print(f"  c = {c}, n = {n:.0e}: k = {k:.3e}; k (n + 1) + log2 M <= n^2: {k * (n + 1) + math.log2(M) <= n * n}; 8/M = {8 / M:.1e} < 4/(3r) = {4 / (3 * r):.1e}")
print("C4")
for n in (100, 10 ** 4):
    c = 3; p = n ** (c + 6) + 1; b = n // 16
    print(f"  n = {n}: n^c/p = {n ** c / p:.2e} < n^-6 = {n ** -6.0:.2e}; false positives <= b (n^-6 + 1/(8b) + 1/p) = {b * (n ** -6.0 + 1 / (8 * b) + 1 / p):.4f} < 1/4; program bits 8b = {8 * b} <= n")
print("C5")
for n in (10, 100, 1000):
    lg = (n + 1) * math.log(2) + math.log(2) - 2 * (1 / 20) ** 2 * 2 * 1024 * n      # each side mean deviates by >= 1/20 from the pooled mean
    print(f"  n = {n}: ln(2^(n+1) x 2 exp(-2 (1/20)^2 2048 n ... )) <= {(n + 1) * math.log(2) + math.log(4) - 2 * (1 / 20) ** 2 * 1024 * n:.1f} < 0: {(n + 1) * math.log(2) + math.log(4) - 2 * (1 / 20) ** 2 * 1024 * n < 0}")
