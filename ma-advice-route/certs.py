#!/usr/bin/env python3
"""Project 154: parameter arithmetic for post 20339899 (exact integers / logs base 2).

A1  W(empty) < 1/4: log2 of 2^Q M^m 2^(sm) beta^(-m) (1 + 1/alpha)^P, per target.
A2  Sizes: |S| <= H; heavy cells 2 H P beta alpha^k against B; zeros of the dense row
    (heavy + frozen probes + decoder cells) against B.
A3  k against r/s and against the positives used by the scheme of project 147.
A4  The last paragraph: floor(B/(2T)) and floor(B/(2TQ)), and (M - m)/Q.
A5  (mine) the averaging bound of DONE.md section 3: threshold on e_max.
A6  (mine) the all-dense scheme of DONE.md section 3: L columns per group, depth, number
    of questions, probes, positives per row and branch."""
from math import ceil, floor, log2, e
for n in (4, 8, 16, 32, 64):
    a, s, r = n ** 3, n * n, n ** 6
    lM = ceil(5 * a / 2); lQ = 2 * a; lT = a; lH = 3 * a; lB = r - 4 * s; lm = lQ
    d = s - floor(log2(n ** 4)); lbeta = 4 * n ** 4 + 4 * a; k = (r - 4 * n ** 4 - 16 * a) // d
    P_over_m_alpha = (2 ** s + 1) / 2 ** d
    per_target = 1 + lM + s - lbeta + P_over_m_alpha * log2(e)          # (Q + m lM + s m - m lbeta + (P/alpha) log2 e) / m, Q = m
    lP = lm + s + 1e-9
    heavy = 1 + lH + lP + lbeta + k * d
    zeros = max(heavy, lH, 2 * s + 1) + 2
    t147 = ceil(r / (s - ceil(6 * log2(n))))
    print(f"n = {n}: A1: P/(m alpha) = {P_over_m_alpha:.1f} <= n^4 + 1 = {n ** 4 + 1}: {P_over_m_alpha <= n ** 4 + 1}; log2 W(empty) <= m x ({per_target:.1f}) < -2: {per_target < 0}")
    print(f"        A2: k d = {k * d} <= r - 4n^4 - 16a = {r - 4 * n ** 4 - 16 * a}; log2(heavy cells) <= {heavy:.0f} = log2 B - {lB - heavy:.0f}; zeros of the dense row <= 2^{zeros:.0f} < B = 2^{lB}: {zeros < lB}")
    print(f"        A3: k = {k} = {k / (r / s):.4f} r/s; project 147 used {t147} positives per copy (and n copies) in the helper row: {t147 > k}")
    print(f"        A4: disjoint fresh sets per failed target >= 2^{lB - 1 - lT}; per question >= 2^{lB - 1 - lT - lQ}; rows >= about 2^{lM - lQ}")
    thr = (lB - 1 - lT - lQ) - 2 - lH - lbeta
    print(f"        A5: e_max d > {thr} = k d + {thr - k * d}, so e_max >= {thr // d + 1} > k = {k}")
    L = n // 4 + 1; lg = lT - ceil(log2(L)); g_ok = lg < 4 * s * L
    questions = (lM - lg) + log2(L) + log2(r) + 1
    print(f"        A6: L = {L} columns per group of 2^{lg} rows: log2(rows) = {lg} < 4sL = {4 * s * L}: {g_ok}; depth <= 2^{lg} L <= T: {lg + log2(L) <= lT}; "
          f"questions 2^{questions:.1f} <= Q = 2^{lQ}: {questions <= lQ}; probes L = {L} <= 2^s; positives per row and branch: 1 <= k")
