#!/usr/bin/env python3
"""Exact small checks for project 116.

Part 1 (count tag).  N queries, Y = the satisfiable ones, f a postprocessor on sets of indices
with values in {0, 1, None}.  The machine on side b with tag r accepts iff some set S of
witnessed queries (S a subset of Y) has |S| > r, or |S| = r and f(S) = b.
Claim: for r < |Y| both sides accept; for r > |Y| neither; for r = |Y| side b accepts iff
f(Y) = b.  Checked for ALL f, Y, r with N <= 3, and for random f with N = 4, 5.

Part 2 (charge).  Stage n freezes 2 sides x (programs of length <= n) x (tags of length <= n),
each with at most 2^(n(H_n - 4)) cells, H_n = min over m >= n of floor(r(m)/m).
Checked exactly: the total through stage m is <= 16 * 2^(m(H_m - 2)) and
<= 16 * 2^(r(m) - 2m), for several coin functions r."""
import itertools, random
from fractions import Fraction as Fr

def subsets(xs):
    return [frozenset(c) for k in range(len(xs) + 1) for c in itertools.combinations(xs, k)]

def accepts(Y, f, r, b):
    for S in subsets(sorted(Y)):
        if len(S) > r: return True
        if len(S) == r and f[S] == b: return True
    return False

def check(N, fs):
    cnt = 0
    all_sets = subsets(range(N))
    for fvals in fs:
        f = dict(zip(all_sets, fvals))
        for Y in all_sets:
            for r in range(N + 2):
                a0, a1 = accepts(Y, f, r, 0), accepts(Y, f, r, 1)
                if r < len(Y): assert a0 and a1
                elif r > len(Y): assert not a0 and not a1
                else: assert a0 == (f[Y] == 0) and a1 == (f[Y] == 1)
                cnt += 1
    return cnt
tot = 0
for N in (1, 2, 3):
    tot += check(N, itertools.product([0, 1, None], repeat=2 ** N))
random.seed(5)
for N in (4, 5):
    tot += check(N, ([random.choice([0, 1, None]) for _ in range(2 ** N)] for _ in range(300)))
print(f"part 1: count-tag case analysis holds in {tot} cases (all f for N <= 3, random f for N = 4, 5)")

def L2(n): return max(1, (n - 1).bit_length())
RS = {"n^2": lambda n: n * n, "n*ceil(log n)^2": lambda n: n * L2(n) ** 2,
      "6n*ceil(log n)": lambda n: 6 * n * L2(n)}
MAXN = 64
for name, r in RS.items():
    q = [None] + [r(m) // m for m in range(1, MAXN + 60)]
    H = [None] * (MAXN + 1)
    for n in range(MAXN, 0, -1):
        H[n] = min(q[n:]) if n == MAXN else min(q[n], H[n + 1])          # nondecreasing r(m)/m in these examples: the window suffices
    start = next(n for n in range(1, MAXN + 1) if H[n] >= 6)
    tot = 0; worst = Fr(0)
    for m in range(start, MAXN + 1):
        progs = 2 ** (m + 1) - 1; tags = 2 ** (m + 1) - 1
        tot += 2 * progs * tags * 2 ** (m * (H[m] - 4))
        assert tot <= 16 * 2 ** (m * (H[m] - 2))
        assert tot * 2 ** (2 * m) <= 16 * 2 ** r(m)
        worst = max(worst, Fr(tot >> max(0, m * (H[m] - 2) - 40), 2 ** min(40, m * (H[m] - 2))))
    print(f"part 2: r(n) = {name}: start at n = {start}; charge bounds hold for all stages up to "
          f"{MAXN} (largest total / 2^(m(H_m-2)) = {float(worst):.3f})")
