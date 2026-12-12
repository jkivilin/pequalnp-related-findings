#!/usr/bin/env python3
"""Project 153: checks for post 20339866 (floating point on Z_3^m via FFT unless noted).

R1  Step 1: a real function on Z_3^m whose characters have support <= d, 2d < m, has the
    same mean square on the whole group and on each slice (total 0, 1, 2); at 2d = m the
    equality fails for a generic function.
R2  Step 2: on Z_3^6 with a free set of 3 trits, truncating the restricted function to
    degree h equals discarding the original frequencies with more than h free positions;
    the mean square of the discarded part over all fixed and free trits is the sum of the
    discarded squared coefficients.
R3  The tail bound (exact rationals / floats): Pr[a (h+1)-set lies in the free set] =
    C(r, h+1)/C(m, h+1); C(d, h+1) C(r, h+1)/C(m, h+1) <= (e r d/((h+1) m))^(h+1) <= 2^-(h+1)
    for r = 1 + 12 h^2, d = floor(m/(100 h)), h = 1..400; the exact probability that a
    support of size d meets the free set in more than h points, for sample parameters.
R4  Step 3 arithmetic with h = ceil(log2(10^10 s)).
R5  Step 4: on Z_3^13 (h = 1, nodes 1, 4, 13) a real function of Fourier degree <= 2 at a
    point y is the signed combination of its averages over y - 1_J, |J| = 1, 4, 13."""
import itertools, math, random
from fractions import Fraction as Fr
from math import comb
import numpy as np
rng = np.random.default_rng(153); random.seed(153)

def rand_lowdeg(m, d):
    F = np.zeros((3,) * m, dtype=complex)
    for alpha in itertools.product(range(3), repeat=m):
        if sum(1 for a in alpha if a) <= d:
            F[alpha] = rng.normal() + 1j * rng.normal()
    for alpha in itertools.product(range(3), repeat=m):                 # make the function real
        neg = tuple((-a) % 3 for a in alpha)
        if alpha <= neg: F[neg] = np.conj(F[alpha])
        if alpha == neg: F[alpha] = F[alpha].real
    return F
def values(F): return np.fft.ifftn(F) * F.size        # f(c) = sum_alpha F[alpha] w^(alpha . c)
def totals(m):
    idx = np.indices((3,) * m); return idx.sum(axis=0) % 3

print("R1")
for (m, d) in ((5, 2), (6, 2), (7, 3), (4, 2), (6, 3)):
    F = rand_lowdeg(m, d); f = values(F); assert np.abs(f.imag).max() < 1e-9; f = f.real
    tot = totals(m); full = float((f ** 2).mean()); sl = [float((f[tot == t] ** 2).mean()) for t in range(3)]
    par = float((np.abs(F) ** 2).sum())
    ok = all(abs(x - full) < 1e-9 * full for x in sl)
    print(f"  m = {m}, d = {d} (2d {'<' if 2 * d < m else '>='} m): full mean square {full:.4f} = Parseval {par:.4f}; slices {sl[0]:.4f}, {sl[1]:.4f}, {sl[2]:.4f}; equal: {ok}")
    assert ok == (2 * d < m)

print("R2")
m, h = 6, 1
for trial in range(5):
    F = rand_lowdeg(m, 3); f = values(F).real; R = sorted(random.sample(range(m), 3)); Rc = [i for i in range(m) if i not in R]
    keep = np.zeros((3,) * m, dtype=bool)
    for alpha in itertools.product(range(3), repeat=m):
        keep[alpha] = sum(1 for i in R if alpha[i]) <= h
    trunc_global = values(np.where(keep, F, 0)).real
    worst = 0.0
    for rho in itertools.product(range(3), repeat=len(Rc)):
        sl = [slice(None)] * m
        for i, v in zip(Rc, rho): sl[i] = v
        g = f[tuple(sl)]                                   # restricted function on the free trits
        G = np.fft.fftn(g) / g.size
        for beta in itertools.product(range(3), repeat=3):
            if sum(1 for b in beta if b) > h: G[beta] = 0
        gt = (np.fft.ifftn(G) * G.size).real
        worst = max(worst, float(np.abs(gt - trunc_global[tuple(sl)]).max()))
    disc = f - trunc_global
    assert worst < 1e-9 and abs(float((disc ** 2).mean()) - float((np.abs(F[~keep]) ** 2).sum())) < 1e-9
print("  5 random functions and free sets: the two truncations agree at every restriction; mean square of the discarded part = sum of discarded squared coefficients")

print("R3")
cnt = 0
for (mm, r, k) in ((20, 7, 3), (50, 13, 2), (100, 49, 5)):
    assert Fr(comb(mm - k, r - k), comb(mm, r)) == Fr(comb(r, k), comb(mm, k)); cnt += 1
worst = 0.0
for hh in range(1, 401):
    r = 1 + 12 * hh * hh
    for mm in (max(r, 100 * hh * (hh + 1)), 10 * 100 * hh * (hh + 1), 10 ** 9):
        d = mm // (100 * hh)
        base = math.e * r * d / ((hh + 1) * mm); worst = max(worst, base)
        assert base <= 0.5
        if d >= hh + 1:
            lg = (math.lgamma(d + 1) - math.lgamma(hh + 2) - math.lgamma(d - hh) + math.lgamma(r + 1) - math.lgamma(r - hh)
                  - math.lgamma(mm + 1) + math.lgamma(mm - hh))
            assert lg <= (hh + 1) * math.log(base) + 1e-6
print(f"  subset probability identity: {cnt} cases; h = 1..400, three values of m each: largest e r d/((h+1) m) = {worst:.4f} <= 1/2, and the binomial product is below its power bound")
for (mm, d, r, hh) in ((5000, 50, 13, 1), (20000, 100, 49, 2), (200000, 400, 301, 5)):
    p = Fr(0)
    for t in range(hh + 1, min(d, r) + 1): p += Fr(comb(d, t) * comb(mm - d, r - t), comb(mm, r))
    print(f"    m = {mm}, d = {d}, r = {r}, h = {hh}: exact Pr[more than h free positions] = {float(p):.3e} <= C(d,h+1)C(r,h+1)/C(m,h+1) = "
          f"{comb(d, hh + 1) * comb(r, hh + 1) / comb(mm, hh + 1):.3e} <= 2^-(h+1) = {2.0 ** -(hh + 1):.3e}")
    assert p <= Fr(comb(d, hh + 1) * comb(r, hh + 1), comb(mm, hh + 1))

print("R4")
for s in (10, 10 ** 6, 10 ** 12, 10 ** 30):
    hh = math.ceil(math.log2(1e10 * s)); E = 1e-8
    val = 2 * E + 6 * 2.0 ** -(hh + 1) * (2 * s + 2 * E)
    print(f"  s = {s:.0e}: h = {hh}, r = {1 + 12 * hh * hh}; 2E + 6 x 2^-(h+1) (2s + 2E) = {val:.3e} < 1e-6: {val < 1e-6}; times 5: {5 * val:.3e} < 5e-6")

print("R5")
js = [1, 4, 13]; w = []
for i in range(3):
    x = Fr(1)
    for k in range(3):
        if k != i: x *= Fr(js[k], js[k] - js[i])
    w.append(x)
om = np.exp(2j * np.pi / 3); r = 13; tests = 0
for trial in range(4):
    freqs = []
    for _ in range(12):
        sup = random.sample(range(r), random.randint(0, 2)); al = [0] * r
        for i in sup: al[i] = random.randint(1, 2)
        freqs.append((np.array(al), rng.normal() + 1j * rng.normal()))
    def val(c): return sum(2 * (co * om ** int(al @ c)).real for al, co in freqs)
    y = np.array([random.randrange(3) for _ in range(r)])
    tot = 0.0
    for j, wj in zip(js, w):
        acc = 0.0; n = 0
        for J in itertools.combinations(range(r), j):
            c = y.copy(); c[list(J)] = (c[list(J)] - 1) % 3; acc += val(c); n += 1
        tot += float(wj) * acc / n
    assert abs(tot - val(y)) < 1e-8; tests += 1
print(f"  {tests} random real functions of Fourier degree <= 2 on Z_3^13: value at y = signed combination over shifts by 1, 4, 13 positions (weights {w[0]}, {w[1]}, {w[2]})")
