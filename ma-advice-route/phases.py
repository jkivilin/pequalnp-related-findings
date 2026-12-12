#!/usr/bin/env python3
"""Exact check of the bookkeeping of the phase construction, on random runs (project 119).

Abstract model.  Programs are binary strings.  score = length + charges.  Lengths n = 1, 2, ...
are processed one per step; phase s includes the programs of score <= s.  At each step an
arbitrary set of included programs "rejects a side" (random, with per-program rates; some
programs stop rejecting after a while, some never stop).
  - If some included program rejects: charge one of least score (ties lexicographic) and
    forbid markers through F(n) (a stand-in for 2^(n^2); here F(n) = n + reach).
  - Otherwise: if n is beyond the forbidden bound, place a marker and start phase s + 1.
Checked in every run:
  1. within a phase the number of charges is at most sum over |P| <= s of (s - |P| + 1);
  2. every phase observed to end does so with a marker, and no marker lies in (m, F(m)] for
     any charged step m (so a charged rejection is never within reach of a later marker);
  3. for every program P and every value D: the number of steps, in phases s >= D, at which P
     is included, has score exactly D, rejects, and is not the one charged, is at most
     sum over Q != P with |Q| <= D of (D - |Q| + 1);
  4. a program whose rejections stop is charged only finitely often and its score stabilises
     (observed: unchanged over the last half of the run)."""
import random, itertools
random.seed(9)
def progs(maxlen):
    return ["".join(b) for d in range(1, maxlen + 1) for b in itertools.product("01", repeat=d)]
runs = 0; phases_total = 0; worst3 = 0.0
for trial in range(200):
    maxlen = random.choice([2, 3, 4]); steps = random.choice([3000, 8000]); reach = random.choice([1, 5, 20])
    P = progs(maxlen)
    rate = {q: random.choice([0.0, 0.01, 0.2, 1.0]) for q in P}
    stop = {q: random.choice([0, 50, 500, 10 ** 9]) for q in P}     # stops rejecting after this step
    ch = {q: 0 for q in P}; s = 1; bound = 0; markers = []; charged_steps = []
    in_phase = 0; lost = {}; hist = {q: [] for q in P}
    for n in range(1, steps + 1):
        inc = [q for q in P if len(q) + ch[q] <= s]
        rej = [q for q in inc if n <= stop[q] and random.random() < rate[q]]
        if rej:
            c = min(rej, key=lambda q: (len(q) + ch[q], q))
            for q in rej:
                if q != c:
                    D = len(q) + ch[q]
                    assert len(c) + ch[c] <= D
                    lost[(q, D)] = lost.get((q, D), 0) + 1
            ch[c] += 1; in_phase += 1
            assert in_phase <= sum(s - len(q) + 1 for q in P if len(q) <= s)          # check 1
            bound = max(bound, n + reach); charged_steps.append(n)
        elif n > bound:
            markers.append(n); s += 1; in_phase = 0; phases_total += 1
        for q in P: hist[q].append(ch[q])
    for m in charged_steps:                                                           # check 2
        assert not any(m < k <= m + reach for k in markers)
    for (q, D), cnt in lost.items():                                                  # check 3
        b = sum(D - len(x) + 1 for x in P if x != q and len(x) <= D)
        assert cnt <= b; worst3 = max(worst3, cnt / b if b else 0)
    for q in P:                                                                       # check 4
        if stop[q] < steps // 2: assert hist[q][steps // 2] == hist[q][-1]
    runs += 1
print(f"{runs} random runs, {phases_total} completed phases: all four checks hold "
      f"(largest lost/bound in check 3: {worst3:.3f})")
