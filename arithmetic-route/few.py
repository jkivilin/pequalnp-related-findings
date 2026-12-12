#!/usr/bin/env python3
"""Project 157: arithmetic for post 20340325.

F1  Ordinary residual bounds over the 16 truth tables: |q^2 - q| <= (B + 1)|e| for |q| <= B, and
    |q_g - b(q_i, q_j)| <= |e_g| + |e_i| + (1 + 2(B + 1))|e_j| for |q_i| <= B (random points);
    the constant: 3 (2B + 3)^2 <= 40 (B + 1)^2 for B >= 1, also with the factor 4 of the
    replaced equalities.
F2  The total 40(B+1)^2 W + L + 5(2W + 2L) < 1e-9 when W < 1e-14/(B+1)^2, for k = 0..10^9.
F3  The final step: residuals < delta = 1/1024, 3 sqrt(5T) + 2T < delta for T < 1e-9,
    10 delta + 18 delta^2 < 1.
F4  Scope: h as a function of k, against h = ceil(log2(1e10 s)) of post 20339866."""
import itertools, math, random
random.seed(157)
print("F1")
cnt = 0
for tt in itertools.product((0, 1), repeat=4):
    b = lambda u, v: tt[0] * (1 - u) * (1 - v) + tt[1] * (1 - u) * v + tt[2] * u * (1 - v) + tt[3] * u * v
    for _ in range(2000):
        B = random.choice([1, 2, 10, 1000.0]); fi, fj = random.randrange(2), random.randrange(2); fg = b(fi, fj)
        qi = random.uniform(-B, B); qj = random.uniform(-50 * B, 50 * B); qg = fg + random.uniform(-5, 5)
        lhs = abs(qg - b(qi, qj)); rhs = abs(qg - fg) + abs(qi - fi) + (1 + 2 * (B + 1)) * abs(qj - fj)
        assert lhs <= rhs + 1e-9
        f = random.randrange(2); q = random.uniform(-B, B); assert abs(q * q - q) <= (B + 1) * abs(q - f) + 1e-12
        cnt += 1
worst = max(max(3 + (B + 1) ** 2, 3 * (2 * B + 3) ** 2, 4 * 3) / (B + 1) ** 2 for B in [1 + 0.01 * i for i in range(100000)])
print(f"  {cnt} random points over the 16 tables: both bounds hold; total constant: sup over B >= 1 of 3(2B+3)^2/(B+1)^2 = {worst:.2f} <= 40")
print("F2")
for k in (0, 1, 10, 10 ** 3, 10 ** 6, 10 ** 9):
    J = k + 16 * k * k; h = math.ceil(math.log2(1e14 * (1 + J)))
    for B in (1, 1000):
        W = 1e-14 / (B + 1) ** 2; L = 6 * 2.0 ** -(h + 1) * (J + W)
        tot = 40 * (B + 1) ** 2 * W + L + 5 * (2 * W + 2 * L)
        assert tot < 1e-9
    print(f"  k = {k}: |J| <= {J}, h = {h}, m >= {1 + 12 * h * h}; L <= {L:.2e}; total <= {tot:.2e} < 1e-9")
print("F3")
d = 1 / 1024; T = 1e-9
print(f"  sqrt(1e-9) = {math.sqrt(1e-9):.2e} < delta = {d:.2e}; 3 sqrt(5T) + 2T = {3 * math.sqrt(5 * T) + 2 * T:.2e} < delta; 10 delta + 18 delta^2 = {10 * d + 18 * d * d:.4f} < 1")
print("F4")
for s in (10 ** 6, 10 ** 12, 10 ** 24):
    h153 = math.ceil(math.log2(1e10 * s))
    kstar = max(k for k in (int(2 ** (e / 4)) for e in range(0, 400)) if math.ceil(math.log2(1e14 * (1 + k + 16 * k * k))) <= h153) if h153 >= 47 else 0
    print(f"  s = {s:.0e}: post 20339866 has h = {h153}; this post has a smaller or equal h up to k = about {kstar:.2e} (sqrt(s) = {math.sqrt(s):.1e})")
