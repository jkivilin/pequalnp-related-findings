#!/usr/bin/env python3
"""Project 270 rung 3, card 706594734b55 (self-contained; python3 -I use.py).  The parameters the card asks about:
M < 2^(m+1) n^D, m = 2b, L = 32 n^D, e = 3/n^2, a = 2/n^6, u = b - 1.  Checks with exact rationals that both
hypotheses of the card, u(u-1)a + M((1+e)/2)^(2u)/(L+1) < 1 and e + 2ua < 1, hold for the largest allowed M
whenever 1 <= u <= n^2/6, and reports the largest u for which they still hold."""
from fractions import Fraction as Fr
bad = 0; cnt = 0; rows = []
for n in list(range(2, 41)) + [64, 100]:
    for D in (1, 2, 5):
        e = Fr(3, n * n); a = Fr(2, n ** 6); L = 32 * n ** D
        def ok(u):
            b = u + 1; m = 2 * b; M = 2 ** (m + 1) * n ** D - 1
            return u * (u - 1) * a + M * ((1 + e) / 2) ** (2 * u) / (L + 1) < 1 and e + 2 * u * a < 1
        for u in range(1, n * n // 6 + 1):
            cnt += 1; bad += not ok(u)
        u = 1
        while ok(u + 1) and u < 10 ** 6: u += 1
        if D == 2: rows.append((n, n * n // 6, u, round(u / (n * n), 4)))
print(f"{cnt} cases (n, D, u) with 1 <= u <= n^2/6 checked: hypotheses fail in {bad}")
print("n, floor(n^2/6), largest u with both hypotheses, ratio u/n^2 (D = 2):", rows[:6], "...", rows[-3:])
