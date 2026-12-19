#!/usr/bin/env python3
"""Project 369. The size threshold, the known lower bound shape and the subcube-fibre ceiling
for negation-limited circuits of a monotone f, as functions of the block width D.
All quantities as log2. Self-contained; run as python3 -I curve.py.

threshold U(D)  = ceil(n/D) * (n+1)^D * (2s + 4n^2 + 2nD + 6)   [358 bandSize_le, a + D <= n;
                  thresholds and Fischer's inverter, polynomial, not included]
negations r(D)  = ceil(log2(ceil(n/D)))                          [Kardes Thm 5.2 with D free]
ceiling  B(D)   = D' * 2^D',  D' = ceil((n+1)/2^r)               [348, Proposition B / 6a]
known lower     = 2^(c sqrt(D)/log2 D), constant c not known; shown with c = 1 as a shape only
"""
import math

def r_of(n, D):
    return math.ceil(math.log2(math.ceil(n / D)))

def log2_U(n, D, s):
    return math.log2(math.ceil(n / D)) + D * math.log2(n + 1) + math.log2(2 * s + 4 * n * n + 2 * n * D + 6)

def log2_B(n, D):
    r = r_of(n, D)
    Dp = math.ceil((n + 1) / 2 ** r)
    return math.log2(Dp) + Dp, Dp

def main():
    print("s = n^2 throughout.  Columns: D, NOT gates r, log2 threshold, log2 ceiling (D'),"
          " sqrt(D)/log2(D), n (max useful log2 size)")
    for e in (10, 20, 40):
        n = 2 ** e
        L = e
        Ds = [1, 2, 4, 16, max(1, L // 4), L, L * L, L ** 3, int(math.isqrt(n))]
        seen = set()
        print(f"n = 2^{e}")
        for D in Ds:
            if D in seen or D > n:
                continue
            seen.add(D)
            u = log2_U(n, D, n * n)
            b, Dp = log2_B(n, D)
            assert b < u, (n, D, b, u)          # S2
            assert Dp <= D + 1, (n, D, Dp)
            shape = math.sqrt(D) / math.log2(D) if D > 2 else float("nan")
            print(f"  D={D:>9}  r={r_of(n, D):>3}  log2 U={u:>14.1f}  log2 B={b:>10.1f} (D'={Dp})"
                  f"  sqrtD/logD={shape:>9.2f}  n={n}")
    # S2 for all D on a full small range, and the Thm 5.2 row D = 2^c
    for n in range(3, 400):
        for D in range(1, n + 1):
            b, Dp = log2_B(n, D)
            assert b < log2_U(n, D, 1), (n, D)
            assert Dp <= D + 1
    for n in (2 ** 10, 2 ** 20):
        for c in (1, 2, 3):
            D = 2 ** c
            assert r_of(n, D) == math.ceil(math.log2(n)) - c    # Kardes Thm 5.2: ceil(log2 n) - c
    print("checked: ceiling < threshold for all 3 <= n < 400, 1 <= D <= n (s = 1);"
          " r(2^c) = ceil(log2 n) - c at n = 2^10, 2^20")
    print("ALL OK")

main()
