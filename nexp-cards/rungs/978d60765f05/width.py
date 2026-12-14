#!/usr/bin/env python3
"""Project 270 rung 8, card 978d60765f05 (self-contained; python3 -I width.py).  Sharpness of the width 2n-1.
(a) width 2n-2: H = (F2^(n-1) x 0) + (0 x F2^(n-1)) + {(1..1, 1..1)} has 2^n distinct words and H+H is the whole
    space, so no shift gives a disjoint translate; checked for n = 2..9.
(b) width 2n-1: 1 + C(2^n, 2) < 2^(2n-1) for n >= 2 (so some shift is outside H+H), and exhaustively for n = 2
    (all 4-element multisets of 3-bit words): a shift with H and H+a disjoint always exists.
(c) n = 1, width 1: H = {0, 1} has no such shift."""
import itertools
from math import comb
ok_a = True
for n in range(2, 10):
    h = n - 1; full = (1 << h) - 1
    H = {u << h for u in range(1 << h)} | {v for v in range(1 << h)} | {(full << h) | full}
    sums = {x ^ y for x in H for y in H}
    ok_a &= len(H) == 2 ** n and len(sums) == 2 ** (2 * n - 2)
print("(a) width 2n-2 construction has 2^n words and H+H = everything for n = 2..9:", ok_a)
print("(b) 1 + C(2^n,2) < 2^(2n-1) for n = 2..60:", all(1 + comb(2 ** n, 2) < 2 ** (2 * n - 1) for n in range(2, 61)),
      "; equality form 2^(2n-1) - 2^(n-1) + 1:", all(1 + comb(2 ** n, 2) == 2 ** (2 * n - 1) - 2 ** (n - 1) + 1 for n in range(1, 61)))
bad = 0; cnt = 0
for H in itertools.combinations_with_replacement(range(8), 4):
    cnt += 1
    if not any(all((x ^ a) not in H for x in H) for a in range(8)): bad += 1
print(f"    n = 2 exhaustive: {cnt} lists of four 3-bit words, lists with no disjoint translate: {bad}")
print("(c) n = 1: shifts with {0,1} disjoint from its translate:", [a for a in range(2) if all((x ^ a) not in (0, 1) for x in (0, 1))])
