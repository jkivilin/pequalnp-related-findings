#!/usr/bin/env python3
"""Exact budget check for the lower-bound construction.

Stage s: codes of length < ceil(log2 s) (at most 2^ceil(log2 s) - 1 of them, prefix-free),
2^s advice strings, 2p(s) paired inputs, one accepting path each, at most Q(s) = s*2^s cells.
charged(m) = sum over stages n0..m.  Conditions at every stage m >= n0:
  (R)  Q(m) <= 2^r/6                 (one overshoot keeps a padded row at density <= 1/3)
  (S)  6*charged(m) < 2^(b+r)        (some row of every length-m input stays live)
Reports, for margins r = m + cr*L and b + r = 2m + cs*L with L = ceil(log2 m), the least n0
from which both hold for all m up to MAXM."""
from math import ceil, log2
MAXM = 400
def L(m): return max(1, ceil(log2(m)))
def p(m): return m + L(m)
def stage(s): return ((1 << L(s)) - 1) * (1 << s) * 2 * p(s) * s * (1 << s)

for cr in (1, 2, 4):
    ok = [m for m in range(4, MAXM + 1) if 6 * m * (1 << m) <= 1 << (m + cr * L(m))]
    bad = [m for m in range(4, MAXM + 1) if m not in ok]
    print(f"(R) r = m + {cr}*ceil(log m): fails at m in {bad[:12]}{'...' if len(bad) > 12 else ''}"
          if bad else f"(R) r = m + {cr}*ceil(log m): holds for all 4 <= m <= {MAXM}")
for cs in (3, 4, 5, 10):
    # least n0 such that with charges counted from n0, (S) holds for all m in n0..MAXM
    best = None
    for n0 in range(4, 200):
        tot = 0; good = True
        for m in range(n0, MAXM + 1):
            tot += stage(m)
            if not 6 * tot < 1 << (2 * m + cs * L(m)): good = False; break
        if good: best = n0; break
    print(f"(S) b + r = 2m + {cs}*ceil(log m): holds for all m in n0..{MAXM} from n0 = {best}")
# how large is charged(m) relative to m^3 4^m
tot = 0
for m in range(4, 61):
    tot += stage(m)
    if m in (8, 16, 32, 60): print(f"charged({m}) / (m^3 4^m) = {tot / (m**3 * 4**m):.3f}")
