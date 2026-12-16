"""Exponent of Theorem D: curves over GF(q^2) with N/g -> q - 1 (A(q^2) = q - 1),
h <= (q+1)^(2g), n = 2 log2(q) (2g + N):  log2 P / n -> (q-1 - 2 log2(q+1)) / (2 log2(q) (q+1))."""
from math import log2
for i in range(2, 9):
    q = 2 ** i
    c = (q - 1 - 2 * log2(q + 1)) / (2 * log2(q) * (q + 1))
    print(f"q = 2^{i}: rate {c:.4f}")
