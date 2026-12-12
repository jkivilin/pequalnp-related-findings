#!/usr/bin/env python3
"""Project 155: checks for post 20340073.

B1  The threshold, in base-2 logarithms: the largest D with R0 (1 + Q/D)^D <= B (lower
    bound: such D do not suffice) and the smallest D with (1 + floor(Q/D))^D >= B + 1 (upper
    bound), against a/2 + (log2 a)/4, for n = 8..512.
B2  A simulation of the adversary on a small row: tests with exactly computable hitting
    numbers (families of traces with pairwise disjoint positive supports, with and without
    negative probes, also empty positive supports and empty tests), two or three rounds,
    later rounds depending on earlier answers.  Checks: the zeros stay within the
    starting budget, every reported answer is the true answer on the final row, and the
    decoder's cells are zero."""
import math, random
random.seed(155)

print("B1")
for n in (8, 16, 32, 64, 128, 256, 512):
    a, s, r = n ** 3, n * n, n ** 6
    lB = r - 4 * s; lQ = 2 * a
    # log2 R0 = log2(2^s (2^s + 1) + T (Q^2 T + 1) + Q T): the middle term 2^(6a) dominates; 6a < log2 R0 < 6a + 1
    def lower_ok(D, lr0): return lr0 + D * (lQ - math.log2(D)) <= lB           # log2(1 + Q/D) = 2a - log2 D up to 2^(-a)
    def upper_ok(D): return D * (lQ - math.log2(D) - 1e-12) >= lB + 1e-9       # floor(Q/D) + 1 > Q/D
    lo, hi = 1, 4 * a
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if lower_ok(mid, 6 * a + 1): lo = mid
        else: hi = mid - 1
    Dlow = lo
    lo, hi = 1, 4 * a
    while lo < hi:
        mid = (lo + hi) // 2
        if upper_ok(mid): hi = mid
        else: lo = mid + 1
    Dup = lo
    ref = a / 2 + math.log2(a) / 4
    print(f"  n = {n}: a = {a}; no scheme with D <= {Dlow} rounds; a scheme with D = {Dup} rounds; a/2 + (log2 a)/4 = {ref:.2f}; "
          f"differences {Dlow - ref:+.2f} and {Dup - ref:+.2f}; gap {Dup - Dlow} rounds")

print("B2")
def make_test(U, T, rng):
    kind = rng.choice(["cells", "cells", "pairs", "posneg", "emptypos", "none", "few"])
    if kind == "none": return []
    if kind == "emptypos": return [(frozenset(), frozenset([rng.randrange(U)]))]
    size = rng.choice([1, 3, 20, 100, 400, 1200]) if kind != "few" else rng.randint(1, 6)
    cells = rng.sample(range(U), min(U, size * (2 if kind in ("pairs", "posneg") else 1)))
    if kind in ("cells", "few"): return [(frozenset([c]), frozenset()) for c in cells]
    tr = []
    for x, y in zip(cells[0::2], cells[1::2]):
        tr.append((frozenset([x, y]), frozenset()) if kind == "pairs" else (frozenset([x]), frozenset([y])))
    return tr
def tau(test, Z):
    alive = [t for t in test if not (t[0] & Z)]
    if not alive: return 0, alive
    if any(not t[0] for t in alive): return math.inf, alive
    return len(alive), alive                          # positive supports are pairwise disjoint within a test
runs = 0; maxfrac = 0.0
for inst in range(300):
    rng = random.Random(inst)
    sizes = rng.choice([(2, 2), (3, 1), (1, 3), (2, 1, 1), (1, 1, 2)]); Q = sum(sizes); T = 2
    L = Q * Q * T + 1; dec = 5; R0 = dec + T * L + Q * T
    budget = R0
    for q in sizes: budget *= (1 + q)
    U = budget + rng.randint(0, 500); Z = set(); answers = []; tests = []
    rem = [R0]
    for q in reversed(sizes[1:]): rem.append(rem[-1] * (1 + q))
    rem = rem[::-1]                                   # rem[j] = budget for everything after batch j
    for j, q in enumerate(sizes):
        trng = random.Random(hash((inst, j, tuple(answers))) & 0xFFFFFFFF)
        batch = [make_test(U, T, trng) for _ in range(q)]
        killed = [False] * q; used = 0
        while True:
            cand = [(tau(batch[i], Z)[0], i) for i in range(q) if not killed[i]]
            cand = [c for c in cand if c[0] <= rem[j]]
            if not cand: break
            t, i = min(cand); alive = tau(batch[i], Z)[1]
            hs = {next(iter(tr[0])) for tr in alive}; assert len(hs) == t
            Z |= hs; used += t; killed[i] = True
        assert used <= q * rem[j]
        for i in range(q):
            answers.append(not killed[i]); tests.append(batch[i])
            if not killed[i]: assert tau(batch[i], Z)[0] > rem[j]
    drng = random.Random(hash((inst, tuple(answers))) & 0xFFFFFFFF)
    deccells = set(drng.sample(range(U), dec)); Z |= deccells
    lists = []
    for test, ans in zip(tests, answers):
        if not ans: lists.append(None); continue
        t, alive = tau(test, Z); assert t > T * L
        empt = [tr for tr in alive if not tr[0]]
        lists.append([empt[0]] * L if empt else alive[:L])
    for attempt in range(200):
        choice = [None if l is None else random.choice(l) for l in lists]
        ok = all(not (c1[1] & c2[0]) for a_, c1 in enumerate(choice) if c1 for b_, c2 in enumerate(choice) if c2 and a_ != b_)
        if ok: break
    assert ok
    zeros = set(Z)
    for c in choice:
        if c: zeros |= c[1]
    assert len(zeros) <= budget <= U
    for test, ans in zip(tests, answers):
        truth = any(not (tr[0] & zeros) and tr[1] <= zeros for tr in test)
        assert truth == ans
    assert deccells <= zeros
    maxfrac = max(maxfrac, len(zeros) / budget); runs += 1
print(f"  {runs} random instances (2 or 3 rounds, 4 tests, T = 2): all answers true on the final row, decoder cells zero, zeros within the starting budget "
      f"(largest fraction used {maxfrac:.3f})")
