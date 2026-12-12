#!/usr/bin/env python3
"""Project 159: arithmetic for post 20340826 (base-2 logarithms).

Q1  Query model: r = n^4, L = r - 9n; the count 2^(n+L+2n) + 2^(n+2n^2+1) + 2^n against 2^(r-6n);
    zeros per row against density 1 - 2^(-4n); the number of middle strings 2^(r-1-m) against
    the count; costs in [r - 9n, r + O(log n)]; the cutoff (1 - 1/u)(r + 10 log2 n) against L.
Q2  Circuit consequence: q = floor(H/2); per-group fraction 2^(-(H-q-1)); sample size
    ceil((k + n + 1)/(H - q - 1)) for k = n^2 and k = n^d; union bound exponent; density of
    the AND; the number of moves with four costs."""
import math
print("Q1")
for n in (8, 16, 64, 256):
    r = n ** 4; L = r - 9 * n; m = math.ceil(math.log2(r)); u = int(round(n ** 0.25)); u -= u ** 4 > n
    c1 = n + L + 2 * n; c2 = n + 2 * n * n + 1
    cnt = max(c1, c2) + 1
    cutoff = (1 - 1 / u) * (r + 10 * math.log2(n)) if u > 1 else float("nan")
    print(f"  n = {n}: r = {r}, L = {L}; count <= 2^{cnt} with r - 6n = {r - 6 * n} (first term 2^{c1}, second 2^{c2}); "
          f"zeros per row <= 2^{cnt} + r < 2^(r - 4n) = 2^{r - 4 * n}: {cnt + 1 < r - 4 * n}; middle strings 2^{r - 1 - m} > count: {r - 1 - m > cnt}; "
          f"u = {u}, cutoff (1 - 1/u)(r + 10 log2 n) = {cutoff:.0f} < L: {cutoff < L}")
print("Q2")
for n in (10 ** 4, 10 ** 8):
    u = int(round(n ** 0.25)); u -= u ** 4 > n; H = u * u; q = H // 2; g = H - q - 1
    for name, k in (("n^2", n * n), ("n^6", n ** 6)):
        N = math.ceil((k + n + 1) / g)
        print(f"  n = {n:.0e}, k = {name}: H = {H}, q = {q}, per-group fraction <= 2^-{g}; sample size {N:.3e}; union exponent (k + n) - {g} N = {(k + n) - g * N} < 0; "
              f"AND rejects at most N 2^(-4n) = 2^({math.log2(N):.1f} - {4 * n})")
    print(f"      four costs: at most (4d - 8) u ln n moves; for d = 3: {4 * u * math.log(n):.0f}")
