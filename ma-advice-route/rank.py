#!/usr/bin/env python3
"""A tiny verifier whose centered acceptance vectors have full dimension.

Rows are indexed by a Merlin string pi in {0,1}^b, columns by coins rho in {0,1}^r, r >= b+2.
V(pi, rho) = 1 iff <pi, rho[0:b]> = 1 (mod 2) and rho[b] = rho[b+1] = 0.
Every row has density <= 1/8 (a legal NO row), and the circuit has O(b) gates.
The script computes the exact rank over the rationals of the centered rows."""
from fractions import Fraction as Fr
def rank(M):
    M = [row[:] for row in M]; r = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(r + 1, len(M)):
            if M[i][c] != 0:
                q = M[i][c] / M[r][c]
                M[i] = [a - q * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
for b in range(1, 6):
    r = b + 2
    rows = []
    for pi in range(1 << b):
        f = [1 if (bin(pi & (rho & ((1 << b) - 1))).count("1") & 1) and not (rho >> b) else 0
             for rho in range(1 << r)]
        mu = Fr(sum(f), 1 << r)
        assert mu <= Fr(1, 3)
        rows.append([x - mu for x in f])
    print(f"b={b} r={r}: rows {1 << b}, rank of centered rows {rank(rows)} (zero row for pi=0)")
