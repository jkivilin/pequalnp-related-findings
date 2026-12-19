#!/usr/bin/env python3
"""Project 366, step 2. Where does the 365 inequality
    floor(b^(7/80)/(2e11)) < 100(p+1)((p-1)ceil(4 ln(4S+4)))^d
exclude a given size S?  Self-contained; run as python3 -I check_depth.py.
All arithmetic in logarithms (floats); b = 10^x."""
import math

LN10 = math.log(10.0)

def lnL(x):
    # ln floor(b^(7/80)/2e11); floor ignored when the value is > 1e6, exact below
    v = 7.0 * x / 80.0 * LN10 - math.log(2e11)
    if v < math.log(1e6):
        f = math.floor(math.exp(v))
        return math.log(f) if f >= 1 else float("-inf")
    return v

def lnN(x, q):
    # N = 3 q b (b-1) / 2 variables
    return math.log(1.5 * q) + 2.0 * x * LN10

def excluded(x, q, p, d, lnS):
    """True when the inequality FAILS at size S, i.e. the theorem excludes S."""
    M = (p - 1) * math.ceil(4.0 * (lnS + math.log(4.0)))
    return lnL(x) >= math.log(100.0 * (p + 1)) + d * math.log(M)

def dmax(x, q, p, lnS):
    d = 0
    while excluded(x, q, p, d + 1, lnS):
        d += 1
    return d

def dmax_exp(x, q, p, eps):
    """Same for S = exp(N^eps): ln M = ln(4(p-1)) + eps ln N (ceiling and the +ln 4 dropped,
    relative error below 1e-6 at these sizes)."""
    lnM = math.log(4.0 * (p - 1)) + eps * lnN(x, q)
    v = lnL(x) - math.log(100.0 * (p + 1))
    return max(0, math.floor(v / lnM))

def main():
    print("largest depth d at which the 365 inequality excludes size S = N^k")
    print("(0 = excludes at no depth).  N = 3qb(b-1)/2, ln N shown for scale.")
    for (q, p) in ((3, 2), (2, 3)):
        print(f"q={q} p={p}")
        print("  log10 b     ln N    k=1  k=2  k=10  k=100   ln N/ln ln N")
        for x in (160, 241, 250, 300, 1000, 10**4, 10**5, 10**6, 10**9):
            n = lnN(x, q)
            row = [dmax(x, q, p, k * n) for k in (1, 2, 10, 100)]
            print(f"  {x:>8} {n:>9.0f}  " + "  ".join(f"{r:>4}" for r in row)
                  + f"   {n / math.log(n):>10.1f}")
    print()
    print("largest depth at which size S = exp(N^eps) is excluded (q=3, p=2)")
    print("  log10 b   eps=0.001  0.005  0.01  0.02  0.04")
    for x in (1000, 10**4, 10**6, 10**9):
        n = lnN(x, 3)
        row = [dmax_exp(x, 3, 2, e) for e in (0.001, 0.005, 0.01, 0.02, 0.04)]
        print(f"  {x:>8}   " + "  ".join(f"{r:>5}" for r in row))
    print()
    # exponent of the lower bound in terms of N: ln S ~ N^(c/d), c = 7/160
    print("exponent c in ln S >= N^(c/d)/const:  7/160 =", 7 / 160)
    # checks
    assert dmax(160, 3, 2, 2 * 160 * LN10) == 0          # nothing at b0 against S = b^2
    assert excluded(241, 3, 2, 2, 2 * 241 * LN10)         # depth 2 from about 10^241
    assert not excluded(240, 3, 2, 2, 2 * 240 * LN10)
    assert excluded(250, 2, 3, 2, 2 * 250 * LN10)
    assert not excluded(249, 2, 3, 2, 2 * 249 * LN10)
    print("ALL OK")

main()
