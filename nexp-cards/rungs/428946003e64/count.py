#!/usr/bin/env python3
"""Card 428946003e64 (self-contained; python3 -I count.py).
Exact count of r x m binary matrices W injective on two r-dimensional subspaces U, V of F_2^m with
dim(U ∩ V) = k.  Claim (by hand): the fraction is  p(r) * p(r - k),  p(j) = prod_{i=1..j} (1 - 2^-i).
Checked exhaustively for all (m, r, k) with m <= 5, r <= 2 and (m, r) = (4, 3), (5, 3) partly (k as available).
Then the size bound: t matrices suffice when (1 - p(r)^2)^t * 2^(2 r m) < 1; printed for a few (m, r)."""
import itertools, math
from fractions import Fraction
def span(vs):
    S = {0}
    for v in vs: S |= {s ^ v for s in S}
    return S
def inj(Wrows, basis):
    # W injective on span(basis): images of the 2^r - 1 nonzero vectors are nonzero
    for s in span(basis):
        if s == 0: continue
        if all(bin(w & s).count("1") % 2 == 0 for w in Wrows): return False
    return True
def p(j):
    out = Fraction(1)
    for i in range(1, j + 1): out *= 1 - Fraction(1, 2 ** i)
    return out
bad = 0; cases = 0
for m, r in ((2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2), (4, 3), (5, 3)):
    for k in range(max(0, 2 * r - m), r + 1):
        # U = e_0..e_{r-1};  V = e_0..e_{k-1}, e_r..e_{2r-k-1}
        U = [1 << i for i in range(r)]
        V = [1 << i for i in range(k)] + [1 << i for i in range(r, 2 * r - k)]
        good = sum(1 for W in itertools.product(range(2 ** m), repeat=r) if inj(W, U) and inj(W, V))
        frac = Fraction(good, 2 ** (m * r)); cases += 1
        if frac != p(r) * p(r - k): bad += 1; print("MISMATCH", m, r, k, frac, p(r) * p(r - k))
print(f"exact count: {cases} cases (m, r, k), mismatches {bad}")
pinf = 1.0
for i in range(1, 200): pinf *= 1 - 2.0 ** -i
print(f"p(infinity) = {pinf:.6f}, p^2 = {pinf * pinf:.6f}; t >= 2rm / log2(1/(1-p^2)) = {2 / -math.log2(1 - pinf * pinf):.3f} * r * m")
for m, r in ((64, 8), (256, 128), (1024, 512)):
    t = math.ceil(2 * r * m / -math.log2(1 - pinf * pinf)) + 1
    print(f"m={m} r={r}: t={t} suffices; target m^(log2 m - 1) = 2^{math.log2(m) * (math.log2(m) - 1):.0f}, t = 2^{math.log2(t):.1f}")
