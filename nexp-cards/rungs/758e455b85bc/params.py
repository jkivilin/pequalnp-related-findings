#!/usr/bin/env python3
"""Project 270 rung 2, card 758e455b85bc (self-contained; python3 -I params.py).  Checks the parameter claim of
the card's note: with n = 2^(ceil(log2 h)^2) + h the flat threshold 2^(4*ceil(sqrt(log2 n))) equals 2^(4(L+1)),
L = ceil(log2 h), hence lies between 16 h^4 and 256 h^4.  Exact integer arithmetic."""
from math import isqrt
def clog2(x): return (x - 1).bit_length()            # ceil(log2 x) for x >= 1
def csqrt_log2(n):
    """ceil(sqrt(log2 n)) exactly: the least t with 2^(t*t) >= n."""
    t = 0
    while (1 << (t * t)) < n: t += 1
    return t
bad = 0; cnt = 0
for h in list(range(2, 3000)) + [2 ** k + d for k in range(12, 40) for d in (-1, 0, 1)]:
    L = clog2(h); n = (1 << (L * L)) + h
    t = csqrt_log2(n); D = 1 << (4 * t); cnt += 1
    if not (t == L + 1 and 16 * h ** 4 <= D <= 256 * h ** 4): bad += 1
print(f"{cnt} values of h checked; exceptions to t = L+1 and 16h^4 <= threshold <= 256h^4: {bad}")
