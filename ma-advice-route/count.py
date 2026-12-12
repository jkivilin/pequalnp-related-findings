#!/usr/bin/env python3
"""Exhaustive check of the counting step of the converse direction.

p pairs; input (i, b) is member b of pair i.  An orientation o in {0,1}^p makes (i, o_i) the YES
of pair i.  An entry (machine, advice) is summarised by its set R of rejected paired inputs.
It "covers" o with threshold t if no YES is rejected and at least t NOs are rejected.
Claim: for every R, the number of orientations covered with threshold t is at most 2^(p-t).
Also reports the exact maximum over R, for each t."""
import itertools, sys

def covered(p, R, t):
    cnt = 0
    for o in range(1 << p):
        ok = True; rej_no = 0
        for i in range(p):
            b = (o >> i) & 1
            if (R >> (2 * i + b)) & 1: ok = False; break      # a YES is rejected
            if (R >> (2 * i + 1 - b)) & 1: rej_no += 1
        if ok and rej_no >= t: cnt += 1
    return cnt

for p in range(1, 7):
    worst = [0] * (p + 2)
    for R in range(1 << (2 * p)):
        for t in range(p + 2):
            c = covered(p, R, t)
            if c > worst[t]: worst[t] = c
    bound = [2 ** (p - t) if t <= p else 0 for t in range(p + 2)]
    ok = all(worst[t] <= bound[t] for t in range(p + 2))
    print(f"p={p}: max covered by threshold t=0..{p+1}: {worst}  bound 2^(p-t): {bound}  holds: {ok}")
    assert ok
