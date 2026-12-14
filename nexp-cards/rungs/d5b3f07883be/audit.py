#!/usr/bin/env python3
"""Project 270 rung 5, card d5b3f07883be (self-contained; python3 -I audit.py).  Numerical audit of the counts in
the card's interleaved construction (rows of Q = 2^(2n + 4 ceil(log2 n)) cells, step j of a length-m program at
priority j*4^m, at most m programs per length m, one path of at most 4^m queries per step, a pair frozen when a
row has Q/4 commitments, each frozen sign costing at most 3n bits of log-mass, cut y^T P y > 100(d+1) r).
(1) queries made by all steps of priority <= T = (r+2)*4^n, against 1.5 n^2 T;
(2) frozen pairs at length n by then, against 6(r+2)/n^2;
(3) the cut: 2 * 5^r * exp(-100(d+1)r/8) / density <= 2^(-d-3), with density >= 2^(-3n|F| - 2);
(4) the pruning loss sum_h (2p)^h 2^(-3nh)."""
import math
def clog2(x): return (x - 1).bit_length()
def queries(n, r):
    T = (r + 2) * 4 ** n; tot = 0; m = 2
    while 4 ** m <= T:
        steps = min(T // 4 ** m, 2 ** (m - 1) + 2)      # a program has at most rank + 2 steps
        tot += m * steps * 4 ** m; m += 1
    return T, tot
bad1 = bad2 = 0; cnt = 0; worst1 = worst2 = 0.0
for n in range(2, 61):
    Q = 2 ** (2 * n + 4 * clog2(n)); p = 2 ** (n - 1)
    rs = sorted(set([0, 1, 2, 3, 5, 10, 100, n ** 4, p // 2, p] + [2 ** k for k in range(0, n)]))
    for r in rs:
        if r > p: continue
        T, tot = queries(n, r); cnt += 1
        F = (4 * tot) // Q
        worst1 = max(worst1, tot / (n * n * T)); worst2 = max(worst2, F * n * n / (r + 2))
        bad1 += tot > 1.5 * n * n * T; bad2 += F * n * n > 6 * (r + 2)
print(f"(1),(2): {cnt} pairs (n, r), n = 2..60: query bound fails in {bad1}, frozen-pair bound fails in {bad2}; "
      f"largest queries/(n^2 T) = {worst1:.3f}, largest |F| n^2/(r+2) = {worst2:.3f}")
def cut_ok(n, r, d):
    F = 6 * (r + 2) / n ** 2
    lhs = math.log(2) + r * math.log(5) - 100 * (d + 1) * r / 8 + (3 * n * F + 2) * math.log(2)
    return lhs <= -(d + 3) * math.log(2)
first = None
for n in range(2, 400):
    if all(cut_ok(n, r, d) for r in list(range(1, 400)) + [10 ** 6] for d in range(0, 12)):
        if first is None: first = n
    else: first = None
print(f"(3): the cut inequality holds for all r >= 1 tested (1..399 and 10^6), d = 0..11, from n = {first} on (tested to n = 399)")
loss = max(sum(2.0 ** (n * h - 3 * n * h) for h in range(1, 40)) for n in range(2, 60))      # (2p)^h = 2^(nh)
print(f"(4): pruning loss sum_h (2p)^h 2^(-3nh) is at most {loss:.6f} for n >= 2 (it is sum_h 2^(-2nh))")
