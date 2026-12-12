#!/usr/bin/env python3
"""Project 222: exhaustive check of the smallest case not covered by a proof:
   2 x 2 matrices over GF(2), l = 4 bits, degree <= 2, M(0) = I:  is  sum_z rank M(z) >= 8  always?
Values at the 4 points of weight 1 and the 6 of weight 2 are free; the 5 heavier values are determined.
A violation needs total <= 7, i.e. at most 5 units of rank on the 10 free points, so those are enumerated with a rank budget."""
import itertools, sys
# 2x2 matrices as 4-bit ints (a b / c d) = a | b<<1 | c<<2 | d<<3
def rk(m):
    a, b, c, d = m & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1
    if (a * d) ^ (b * c): return 2
    return 1 if m else 0
RK = [rk(m) for m in range(16)]; I = 0b1001; byrank = {0: [0], 1: [m for m in range(16) if RK[m] == 1], 2: [m for m in range(16) if RK[m] == 2]}
low = [(i,) for i in range(4)] + list(itertools.combinations(range(4), 2)); idx = {p: n for n, p in enumerate(low)}
triples = list(itertools.combinations(range(4), 3))
tri_idx = [[idx[(i,)] for i in t] + [idx[p] for p in itertools.combinations(t, 2)] for t in triples]
best = 99; count = 0; examples = []
def rec(pos, budget, vals):
    global best, count
    if pos == 10:
        count += 1; tot = 2 + sum(RK[v] for v in vals)
        for ti in tri_idx:
            x = I
            for q in ti: x ^= vals[q]
            tot += RK[x]
        x = I
        for q in range(4, 10): x ^= vals[q]
        tot += RK[x]
        if tot < best: best = tot; examples.clear()
        if tot == best and len(examples) < 3: examples.append(list(vals))
        return
    for rr in range(0, min(2, budget) + 1):
        for m in byrank[rr]:
            vals.append(m); rec(pos + 1, budget - rr, vals); vals.pop()
rec(0, 6, [])
print(f"2 x 2 over GF(2), l = 4, degree <= 2, M(0) = I: {count} assignments with at most 6 units of rank on the points of weight 1 and 2 enumerated; smallest total rank = {best} (claim: >= 8)")
print("examples attaining it (values at weight-1 points, then weight-2 points, as 4-bit matrices):", examples[:2])
assert best >= 8
