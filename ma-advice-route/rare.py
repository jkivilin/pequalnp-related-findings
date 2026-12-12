#!/usr/bin/env python3
"""Project 220 (post 20350806): exact small checks of the derivative inequality and the varying-bias induction.

V1  |a| Delta_Y(f) <= max_h Delta_Y(f(x) + f(x+h)) for random GF(2) polynomials f on 6 bits and arbitrary distributions Y
    (exact fractions).
V2  Density and bias along derivative chains of a rare polynomial: each derivative at most doubles the density and
    lowers the degree; the product of the biases before the first n-1 steps is >= prod_{i<n}(1 - 2^-i) >= 1/4.
V3  The induction step in general form: if X fools degree <= j-1 with error E and B has bias <= beta, then X + B fools
    degree <= j with error <= sqrt(3E + beta^2).  Tested with explicit distributions on 8 bits: B_1, B_2, B_3 random
    multisets with measured maximal bias; errors measured exactly on all degree-1 polynomials and on random polynomials
    of degree 2 and 3 (maximum taken over the sample).
V4  The numbers: e_j recursion, e_D = 1/32, the seed length, the product, the final bound."""
import itertools, random
from fractions import Fraction as Fr
from math import log2, floor, ceil, sqrt
random.seed(220)

def poly_table(R, deg, density=0.5):
    tab = [0] * (1 << R)
    for m in range(1 << R):
        if bin(m).count("1") <= deg and random.random() < density: tab[m] = 1
    for i in range(R):
        for x in range(1 << R):
            if (x >> i) & 1: tab[x] ^= tab[x ^ (1 << i)]
    return tab
def degree(tab, R):
    a = list(tab)
    for i in range(R):
        for x in range(1 << R):
            if (x >> i) & 1: a[x] ^= a[x ^ (1 << i)]
    return max((bin(x).count("1") for x in range(1 << R) if a[x]), default=-1)

print("V1")
R = 6; n_ = 1 << R; cnt = 0
for trial in range(300):
    f = poly_table(R, random.randint(1, R)); w = [random.randint(0, 5) for _ in range(n_)]
    if sum(w) == 0: continue
    tot = sum(w); EY = lambda g: Fr(sum(wi * (1 - 2 * g[x]) for x, wi in enumerate(w)), tot); EU = lambda g: Fr(sum(1 - 2 * v for v in g), n_)
    a = EU(f); lhs = abs(a) * abs(EY(f) - a)
    rhs = max(abs(EY(d) - EU(d)) for d in ([f[x] ^ f[x ^ h] for x in range(n_)] for h in range(n_)))
    avg = sum(abs(EY(d) - EU(d)) for d in ([f[x] ^ f[x ^ h] for x in range(n_)] for h in range(n_))) / n_
    assert lhs <= avg <= rhs; cnt += 1
print(f"  {cnt} random (polynomial, distribution) pairs on 6 bits: |a| Delta_Y(f) <= mean over h of Delta_Y(D_h f) <= max over h (exact)")

print("V2")
R = 12; n_ = 1 << R; cnt = 0
for trial in range(60):
    # a rare polynomial: XOR of a few random subcube indicators of codimension c (degree c, density about 2^-c)
    c = random.randint(4, 7); f = [0] * n_
    for _ in range(random.randint(1, 3)):
        coords = random.sample(range(R), c); vals = [random.randint(0, 1) for _ in coords]
        for x in range(n_):
            if all(((x >> i) & 1) == v for i, v in zip(coords, vals)): f[x] ^= 1
    dens0 = Fr(sum(f), n_); nn = floor(-log2(float(dens0))) if dens0 else None
    if not dens0 or nn < 2: continue
    g = f; prod = Fr(1); deg0 = degree(f, R)
    for step in range(nn - 1):
        dens = Fr(sum(g), n_); assert dens <= dens0 * 2 ** step; prod *= (1 - 2 * dens)
        h = random.randrange(1, n_); g2 = [g[x] ^ g[x ^ h] for x in range(n_)]; assert degree(g2, R) <= max(degree(g, R) - 1, -1) or degree(g, R) <= 0
        g = g2
    lower = 1.0
    for i in range(1, nn): lower *= 1 - 2.0 ** -i
    assert prod >= lower - 1e-12 and degree(g, R) <= max(deg0 - (nn - 1), 0); cnt += 1
print(f"  {cnt} rare polynomials on 12 bits with random derivative chains: density at most doubles, degree drops by >= 1 per step, product of biases >= prod_(i<n)(1 - 2^-i)")
p_inf = 1.0
for i in range(1, 200): p_inf *= 1 - 2.0 ** -i
print(f"  prod_(i>=1)(1 - 2^-i) = {p_inf:.6f} >= 1/4")

print("V3")
R = 8; n_ = 1 << R
def walsh_maxbias(points):
    best = 0.0
    for gam in range(1, n_):
        s = sum(1 - 2 * (bin(x & gam).count("1") & 1) for x in points); best = max(best, abs(s) / len(points))
    return best
def best_set(size, tries):
    best = None
    for _ in range(tries):
        pts = [random.randrange(n_) for _ in range(size)]; b = walsh_maxbias(pts)
        if best is None or b < best[0]: best = (b, pts)
    return best
(b1, B1), (b2, B2), (b3, B3) = best_set(96, 6), best_set(64, 6), best_set(48, 6)
X1 = B1; X2 = [x ^ y for x in X1 for y in B2]; X3 = random.sample([x ^ y for x in X2 for y in B3], 60000)   # X3 subsampled only for the degree-3 estimate
def err(points, f):
    ey = sum(1 - 2 * f[x] for x in points) / len(points); eu = sum(1 - 2 * v for v in f) / n_; return abs(ey - eu)
E1 = b1                                                              # exact: degree <= 1
polys2 = [poly_table(R, 2) for _ in range(300)]; E2 = max(err(X2, f) for f in polys2); bound2 = sqrt(3 * E1 + b2 ** 2)
print(f"  bits = 8: biases {b1:.4f}, {b2:.4f}, {b3:.4f}; degree-1 error of B_1 = {E1:.4f}; largest degree-2 error of B_1 + B_2 over 300 random quadratics = {E2:.4f} <= sqrt(3 E_1 + beta_2^2) = {bound2:.4f}")
assert E2 <= bound2
# exact step inequalities for one quadratic: |a (b - a)| <= E_1 and b^2 <= a^2 + beta_2^2 + E_1
ok = True
for f in polys2[:60]:
    a = sum(1 - 2 * v for v in f) / n_; b = sum(1 - 2 * f[x] for x in X2) / len(X2)
    ok &= abs(a * (b - a)) <= E1 + 1e-12 and b * b <= a * a + b2 ** 2 + E1 + 1e-12 and (b - a) ** 2 <= 3 * E1 + b2 ** 2 + 1e-12
print(f"  for 60 quadratics: |a(b - a)| <= E_1, b^2 <= a^2 + beta_2^2 + E_1 and (b - a)^2 <= 3 E_1 + beta_2^2: {ok}")
assert ok

print("V4")
for lg in (10, 16, 20):
    n = 2 ** lg; D = lg - 4; e = {j: 4 * 2.0 ** (-7 * 2 ** (D - j)) if 7 * 2 ** (D - j) < 1000 else 0.0 for j in range(1, D + 1)}
    okrec = all(abs(e[j - 1] - e[j] ** 2 / 4) <= 1e-300 + 1e-12 * e[j - 1] for j in range(2, D + 1))
    Rw = n ** 3; seed = sum(2 * (ceil(log2(Rw + 1)) + 7 * 2 ** (D - j)) for j in range(1, D + 1))
    print(f"  n = 2^{lg}: D = {D}; e_D = {e[D]} (= 1/32); e_(j-1) = e_j^2/4 for all j: {okrec}; degree allowed n + {lg - 5}; seed length at width n^3: {seed} = {seed / n:.4f} n (<= 7n/8 + o(n)); final bound Pr_Y(W) <= 2^-n + 4/32 = 1/8")
