#!/usr/bin/env python3
"""Checks for project 142.  Integer/rational arithmetic except where complex phases are
summed (tolerance 1e-9).

N1.  Parameters of the post for several N: h = 2^ceil(K sqrt(log2 N)), r = floor(log2 h / 3),
     p = h^(-1/(6d)); log2 of the switching failure (5 p r)^r against -(A+3) log2 N; bundle
     survival h*exp(-h^(1/6)); the saving exponent h^(1/3) against polylog N; junta size
     ceil(log_h N).
N2.  l1 Fourier mass of a cyclic interval in Z_M (normalised transform) against log M, and of
     an arbitrary 0/1 symmetric function of a count (at most M).
N3.  Box step and a MOD3 gate fed by a parity.  Controls in r columns, chi a parity of all
     variables, phi(s) = w^(b s).  For every pair (c0, c1) and every y the corner product of
     phi(chi) is 1 unless the two copies differ in parity on every column, and then it is
     w^(b * 2^r * sigma) with sigma = chi_y(y) * prod_t chi_t(c0_t).
N4.  One factor w^(b chi) in the basis {1, chi}: coefficients -1/2 and +-i sqrt(3)/2, mass
     (1 + sqrt 3)/2 = 1.366; largest correlation with a single character sqrt(3)/2."""
import cmath, itertools, math, random
from math import ceil, floor, log2, exp, log

print("N1")
for logN, d, A, mult in ((1024, 3, 2, 1.0), (1024, 3, 2, 1.5), (4096, 3, 2, 1.5), (4096, 4, 5, 1.5), (65536, 4, 5, 1.2), (2 ** 20, 4, 5, 1.1)):
    K = ceil(mult * math.sqrt(18 * d * (A + 3)))          # the asymptotic requirement is K^2 > 18 d (A + 3)
    logh = ceil(K * math.sqrt(logN)); r = floor(logh / 3)
    logp = -logh / (6 * d)
    fail = r * (log2(5 * r) + logp)                       # log2 of (5 p r)^r
    need = -(A + 3) * logN
    surv = logh / 6                                       # log2 of the exponent: failure is about exp(-2^(logh/6))
    J = ceil(logN / logh)
    print(f"  log2 N = {logN}, K = {K}, d = {d}, A = {A}: log2 h = {logh}, r = {r}, juntas of size {J}; "
          f"log2 (5pr)^r = {fail:.0f} (needed <= {need}): {'ok' if fail <= need else 'NOT ok'}; "
          f"bundle failure about exp(-2^{surv:.0f}); h^(1/3) = 2^{logh / 3:.0f} vs (log2 N)^4 = 2^{4 * log2(logN):.0f}; "
          f"seed h^2 = 2^{2 * logh} bits vs N = 2^{logN}: {'shorter' if 2 * logh < logN else 'NOT shorter than N'}")

print("N2")
for M in (16, 64, 256, 1024, 4096):
    worst = 0.0
    for L in (M // 2, M // 3, M // 5 + 1):
        mass = sum(abs(sum(cmath.exp(-2j * cmath.pi * k * x / M) for x in range(L))) / M for k in range(M))
        worst = max(worst, mass)
    print(f"  M = {M}: largest l1 mass of an interval indicator {worst:.3f}; ratio to ln M {worst / log(M):.3f}")

print("N3")
W3 = [cmath.exp(2j * cmath.pi * e / 3) for e in range(3)]
random.seed(1); cases = 0; alive = 0
for trial in range(40):
    r = random.choice((1, 2, 3)); cb = 2; nd = 2           # r columns of cb control bits, nd data bits
    a_cols = [[random.randrange(2) for _ in range(cb)] for _ in range(r)]
    a_dat = [random.randrange(2) for _ in range(nd)]; b = random.choice((1, 2))
    par = lambda a, v: (-1) ** sum(x & y for x, y in zip(a, v))
    for c0 in itertools.product(itertools.product((0, 1), repeat=cb), repeat=r):
        for c1 in itertools.product(itertools.product((0, 1), repeat=cb), repeat=r):
            differ = all(par(a_cols[t], c0[t]) != par(a_cols[t], c1[t]) for t in range(r))
            for y in itertools.product((0, 1), repeat=nd):
                e = 0
                for eps in itertools.product((0, 1), repeat=r):
                    chi = par(a_dat, y)
                    for t in range(r): chi *= par(a_cols[t], c1[t] if eps[t] else c0[t])
                    e += (1 if sum(eps) % 2 == 0 else -1) * b * chi
                e %= 3
                if not differ: assert e == 0
                else:
                    sigma = par(a_dat, y)
                    for t in range(r): sigma *= par(a_cols[t], c0[t])
                    assert e == (b * (2 ** r) * sigma) % 3
                    alive += 1
                cases += 1
print(f"  {cases} corner products checked (r = 1, 2, 3): trivial unless the copies differ in parity on every column, "
      f"then w^(b 2^r sigma); surviving share {alive / cases:.3f}")

print("N4")
al = (W3[1] + W3[2]) / 2; be = (W3[1] - W3[2]) / 2
print(f"  w^(chi) = ({al.real:.3f}) + ({be.imag:.3f} i) chi: mass {abs(al) + abs(be):.4f}; largest single coefficient {max(abs(al), abs(be)):.4f}; "
      f"so M independent parities need mass between {1 / max(abs(al), abs(be)):.4f}^M and {abs(al) + abs(be):.4f}^M in the linear dictionary")
