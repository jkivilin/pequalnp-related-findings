#!/usr/bin/env python3
"""Slice family with r = floor(k/3) and all q = C(r, t-1) top slices: an explicit (non-optimal) gauge bound.

Witness for one address y = (J, 0) of a top slice: for a pattern a inside J and a free point z,
    u(a, z) = sum over S with a <= S <= J of (-1)^(|S|-|a|) * K_{t-|S|}(z),      u = 0 for other patterns,
where K_e(z) = 2^(-n_f) * sum_{|V| <= e} (-1)^(|z ∩ V|) is the reproducing kernel of the polynomials of degree <= e
on the free cube at the point 0 (sum_z K_e(z) h(z) = h(0) for deg h <= e, and |K_e| <= m(n_f, e) / 2^n_f).
Writing g(a, z) = sum_{S <= a} g_S(z) with deg g_S <= t - |S|, Moebius inversion over the subsets of J gives
sum u g = sum_{S <= J} g_S(0) = g(y).  Hence  max|u| <= 2^j * m(n_f, t) / 2^n_f  and, for d = the q-column residual,
    gauge(d) <= q * 2^j * m(n_f, t) / 2^n_f.
The script evaluates this bound exactly and compares it with eps*beta."""
import math, sys
from fractions import Fraction as Fr
from math import comb
first = None
for k in list(range(40, 121, 8)) + [160, 200, 256, 400, 512, 1024]:
    t = math.ceil(math.log2(k)); j = t - 1; r = k // 3; nf = k - r
    eb = Fr(1, 2 ** (math.ceil(k / 4) + math.ceil(k / 8)))
    m = sum(comb(nf, i) for i in range(t + 1))
    q = min(comb(r, j), 2 ** (nf - 2))
    bound = Fr(q * 2 ** j * m, 2 ** nf)
    ok = bound <= eb
    lo = 3 * q
    print(f'k={k} t={t} r={r} q=C(r,t-1)={q:.3e} log2(bound)={math.log2(bound):.1f} log2(eps*beta)={math.log2(eb):.0f} '
          f'holds={ok} certified min >= 3q ~ 2^{math.log2(lo):.1f} ; k^3 = 2^{3*math.log2(k):.1f} ; budget 2^{k-12}')
