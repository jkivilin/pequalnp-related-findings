#!/usr/bin/env python3
"""Project 158: parameter arithmetic for post 20340629.

P1  Selection: u = floor(n^(1/4)), H = u^2; the number of moves N with
    (1 - 1/u)^N n^(3d) >= n^6 (the product of three lengths, each between n^2 and n^d);
    N < H; the loss H N in log2 |S| against n^(7/8); the clocks (H + 1) n against n^2.
P2  History: tag bits (side, length a < 2^n, census b <= 2^(sqrt n + 1)) against 3n; the
    extension bound T 2^(-4n).
P3  Converse: for target length M = n^q and exponents eps < 1/(3q), delta < eps, the seed
    length and the slice width are below sqrt n, the search time 2^(O(sqrt n)) is below
    2^n, and the widths floor(n^(q delta)) take every integer value in a range.
P4  The review question: bits saved by enumeration with a 2^n time factor (about n)
    against the required k/u >= n^2/u."""
import math
print("P1")
for n in (10 ** 4, 10 ** 6, 10 ** 8, 10 ** 12, 10 ** 16):
    u = int(round(n ** 0.25)); u -= u ** 4 > n; H = u * u
    for d in (3, 10, 40):
        N = math.floor((3 * d - 6) * math.log(n) / -math.log(1 - 1 / u))
        loss = H * N
        print(f"  n = {n:.0e}, d = {d}: u = {u}, H = {H}; moves <= {N} (< H: {N < H}); loss in log2|S| <= {loss:.3e} against n^(7/8) = {n ** 0.875:.3e}: {loss <= n ** 0.875}; "
              f"clock exponent (H+1) n = {(H + 1) * n:.2e} <= n^2: {(H + 1) * n <= n * n}")
print("P2")
for n in (64, 10 ** 4, 10 ** 6):
    bits = 1 + n + (math.isqrt(n) + 2)
    print(f"  n = {n}: tag bits {bits} <= 3n = {3 * n}: {bits <= 3 * n}; T 2^(-4n) = 2^(-{3 * n}) < 1")
print("P3")
for q in (3, 8):
    eps = 1 / (3 * q) * 0.9; delta = eps * 0.8
    for n in (10 ** 6, 10 ** 9):
        M = n ** q; seed = M ** eps; width = M ** delta
        print(f"  q = {q}, n = {n:.0e}: seed length {seed:.1f} and slice width {width:.1f} against sqrt n = {math.sqrt(n):.0f}; "
              f"search over all seeds and slices takes 2^O({math.sqrt(n):.0f}) < 2^n")
    vals = sorted({math.floor((nn ** q) ** delta) for nn in range(1, 200000)})
    full = all(b - a == 1 for a, b in zip(vals, vals[1:]))
    print(f"  q = {q}: floor(n^(q delta)) for n < 200000 takes every integer from {vals[0]} to {vals[-1]}: {full}")
print("P4")
for n in (10 ** 4, 10 ** 8):
    u = int(round(n ** 0.25)); u -= u ** 4 > n
    print(f"  n = {n:.0e}: enumeration within the factor 2^n saves about n = {n:.0e} bits; needed k/u >= n^2/u = {n * n / u:.2e}; ratio {n / u:.0f}; "
          f"clock exponent available over all j < H: {(u * u + 1) * n:.2e} < n^2/u: {(u * u + 1) * n < n * n / u}")
