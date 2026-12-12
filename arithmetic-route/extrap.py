#!/usr/bin/env python3
"""Project 152: checks for post 20339778.

X1  Lagrange extrapolation to 0 from j_i = 1 + 3 i^2, i = 0..D (exact rationals, D <= 120):
    |w_0| = prod (1 + 1/(3 i^2)) < 2, |w_i / w_0| = 2 C(2D, D+i) / ((1 + 3 i^2) C(2D, D)),
    signs alternate, total absolute mass < 5.
X2  Subset averages: C(m-h, j-h)/C(m, j) = C(j, h)/C(m, h); and for random polynomials of
    degree <= 2 in affine functions of single subset bits (m = 13 and 16), the weighted sum
    of the averages over j-subsets, j = 1, 4, 13, equals the value at the empty subset
    (full enumeration, exact).
X3  The residual constants: sqrt(5T) + T and 3 sqrt(5T) + 2T against 1/64 at T = 5e-6.
X4  The ceiling: T_D((4N + 1 - 2z)/(4N - 1)) is at most 1 for 1 <= z <= 4N and equals
    cosh(D arccosh(1 + 2/(4N - 1))) at z = 0.
X5  The layer identity: D + ||f - v_last||^2 = 2 sum <(I - P_i) f, v_(i-1) - v_i>, D <= 4A,
    ||f - v_last||^2 <= A, on random subspaces (floating point)."""
import itertools, math, random
from fractions import Fraction as Fr
from math import comb
import numpy as np
random.seed(152); np.random.seed(152)

def weights(D):
    js = [1 + 3 * i * i for i in range(D + 1)]; w = []
    for i in range(D + 1):
        x = Fr(1)
        for k in range(D + 1):
            if k != i: x *= Fr(js[k], js[k] - js[i])
        w.append(x)
    return js, w
print("X1")
worst = 0; worst0 = 0
for D in list(range(1, 41)) + [60, 80, 120]:
    js, w = weights(D)
    assert sum(w) == 1
    w0 = Fr(1)
    for i in range(1, D + 1): w0 *= 1 + Fr(1, 3 * i * i)
    assert w[0] == w0 and w0 < 2
    for i in range(1, D + 1):
        assert abs(w[i] / w0) == Fr(2 * comb(2 * D, D + i), (1 + 3 * i * i) * comb(2 * D, D))
        assert (w[i] > 0) == (i % 2 == 0)
    mass = sum(abs(x) for x in w); assert mass < 5
    worst = max(worst, float(mass)); worst0 = max(worst0, float(w0))
lim0 = math.sinh(math.pi / math.sqrt(3)) / (math.pi / math.sqrt(3))
print(f"  D = 1..40, 60, 80, 120: both formulas exact; largest |w_0| = {worst0:.4f} (limit sinh(pi/sqrt 3)/(pi/sqrt 3) = {lim0:.4f}); "
      f"largest absolute mass {worst:.4f} < 5")

print("X2")
cnt = 0
for m in range(1, 15):
    for j in range(0, m + 1):
        for h in range(0, m + 1):
            lhs = Fr(comb(m - h, j - h), comb(m, j)) if j >= h else Fr(0)
            assert lhs == Fr(comb(j, h), comb(m, h)); cnt += 1
js, w = weights(2); tests = 0
for m in (13, 16):
    for trial in range(4):
        nent = 6                                           # six "adjacency entries", each affine in one subset bit
        ent = [(random.randrange(m), random.randint(-2, 2), random.randint(-2, 2)) for _ in range(nent)]
        terms = [(random.randint(-3, 3), random.sample(range(nent), random.randint(0, 2)) + ([random.randrange(nent)] if random.random() < 0.3 else []))
                 for _ in range(8)]
        terms = [(c, t[:2]) for c, t in terms]
        def P(J):
            vals = [a + b * (e in J) for (e, a, b) in ent]; s = 0
            for c, t in terms:
                x = c
                for i in t: x *= vals[i]
                s += x
            return s
        tot = Fr(0)
        for j, wj in zip(js, w):
            acc = 0; n = 0
            for J in itertools.combinations(range(m), j): acc += P(set(J)); n += 1
            tot += wj * Fr(acc, n)
        assert tot == P(set()); tests += 1
print(f"  identity: {cnt} cases; extrapolation of degree-2 polynomials from subset sizes {js}: {tests} random polynomials, exact")

print("X3")
T = 5e-6
print(f"  T = 5e-6: sqrt(5T) + T = {math.sqrt(5 * T) + T:.6f}, 3 sqrt(5T) + 2T = {3 * math.sqrt(5 * T) + 2 * T:.6f} < 1/64 = {1 / 64:.6f}: {3 * math.sqrt(5 * T) + 2 * T < 1 / 64}")

print("X4")
for N in (10 ** 3, 10 ** 5):
    for mult in (0.5, 1, 4, 16):
        D = int(mult * math.sqrt(N))
        z = np.arange(1, 4 * N + 1, dtype=float); arg = (4 * N + 1 - 2 * z) / (4 * N - 1)
        assert arg.min() >= -1 - 1e-12 and arg.max() <= 1 + 1e-12
        v0 = math.cosh(D * math.acosh(1 + 2 / (4 * N - 1)))
        print(f"  N = {N}, D = {D} = {mult} sqrt(N): arguments on X in [-1, 1]; value at the Y point {v0:.3e} (cosh(D/sqrt N) = {math.cosh(D / math.sqrt(N)):.3e})")

print("X5")
worstD = worstS = 0.0
for trial in range(1000):
    n = random.randint(4, 30); K = random.randint(1, 25)
    f = np.random.randn(n); v = f.copy(); Dsum = 0.0; A = 0.0; rhs = 0.0
    for i in range(K):
        r = random.randint(1, n - 1); Q, _ = np.linalg.qr(np.random.randn(n, r)); Pm = Q @ Q.T
        if random.random() < 0.5: Pm = np.eye(n) - 0.999 * (np.eye(n) - Pm) if False else Pm
        v2 = Pm @ v; Dsum += float((v - v2) @ (v - v2)); A += float((f - Pm @ f) @ (f - Pm @ f)); rhs += 2 * float((f - Pm @ f) @ (v - v2)); v = v2
    dist = float((f - v) @ (f - v))
    assert abs(Dsum + dist - rhs) < 1e-8 * (1 + abs(rhs)) and Dsum <= 4 * A + 1e-9 and dist <= A + 1e-9
    if A > 1e-12: worstD = max(worstD, Dsum / A); worstS = max(worstS, dist / A)
print(f"  1000 random sequences of up to 25 projections: identity holds; largest D/A = {worstD:.3f} (bound 4), largest squared distance / A = {worstS:.3f} (bound 1)")
