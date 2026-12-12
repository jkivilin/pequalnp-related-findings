#!/usr/bin/env python3
"""Parameter arithmetic for project 147 (exact; exponents of two, or exact fractions).

R1.  Claim 1 (reserve, then delete): a = n^3, s = n^2, r = n^6, Q = 2^(2a), T = 2^a, H = Q T,
     M = 2^ceil(5a/2), B = U 2^(-4s); groups of g = 2^floor(3a/4) targets; d = s - ceil(6 log2 n),
     t = ceil(r/d), n copies.  Checks: n t 2^d <= 2^s; N = g t 2^d; the three failure terms
     N (B/U)^n, n N H / U, (n N)^2 / U as exponents; probes of one test n N + g <= T; prefix
     questions (M/g)(n r + 1) <= Q; committed cells (M/g)(n r + 1)(n N + g) <= H; record bits
     (M/g) n r <= Q; positive probes t against r/s.
R2.  Claim 2: lambda = 2, h = floor((r - 10a)/s): log2 K <= ceil(5a/2) + s + 1 + (h+1) s + 1
     (using (2^s + 1)^(h+1) <= 2^((h+1)s + 1)), against r - 7a; H + K + 4HK <= B; h against r/s.
R3.  The cheap refusals of DONE.md section 3, counted: rows given up and zeros committed."""
from math import ceil, floor, log2
from fractions import Fraction as Fr
for n in (16, 32, 64):
    a, s, r = n ** 3, n * n, n ** 6
    logQ, logT = 2 * a, a; logH = 3 * a; logM = ceil(5 * a / 2); logB = r - 4 * s
    logg = (3 * a) // 4; d = s - ceil(6 * log2(n)); t = ceil(r / d)
    lognt2d = log2(n * t) + d
    logN = logg + log2(t) + d
    e1 = logN - 4 * s * n                     # N (B/U)^n
    e2 = log2(n) + logN + logH - r            # n N H / U
    e3 = 2 * (log2(n) + logN) - r             # (n N)^2 / U
    probes = log2(n) + logN + 1               # n N + g
    groups = logM - logg
    qs = groups + log2(n * r + 1)
    cells = qs + probes
    rec = groups + log2(n * r)
    print(f"n = {n}: R1: n t 2^d = 2^{lognt2d:.2f} <= 2^{s}: {lognt2d <= s}; failure exponents {e1:.0f}, {e2:.0f}, {e3:.0f} (all negative: {max(e1, e2, e3) < 0}); "
          f"probes 2^{probes:.1f} <= T = 2^{logT}: {probes <= logT}; questions 2^{qs:.1f} <= Q = 2^{logQ}: {qs <= logQ}; "
          f"cells 2^{cells:.1f} <= H = 2^{logH}: {cells <= logH}; record 2^{rec:.1f} <= 2^{logQ}: {rec <= logQ}; "
          f"positive probes t = {t} = {t / (r / s):.5f} r/s")
    h = (r - 10 * a) // s
    logK = logM + s + 1 + (h + 1) * s + 1
    ok = logK <= r - 7 * a and 2 + logH + logK <= logB
    print(f"        R2: h = {h} = {h / (r / s):.5f} r/s; log2 K <= {logK} vs r - 7a = {r - 7 * a}: {logK <= r - 7 * a}; H + K + 4HK <= B: {ok}; M > b + 1: {logM > logQ}")
    print(f"        R3: refusing all group tests: 1 row given up (the helper), 0 zeros; refusing a two-step variant: {2 ** 0} zero per target, "
          f"at most 2^{logM} zeros in total, one per row, against B = 2^{logB} per row")
