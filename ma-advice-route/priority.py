#!/usr/bin/env python3
"""Exact check of the charging lemma behind the priority construction, on random runs.

Programs are binary strings (length d >= 1); at stage n only programs of length <= n exist.
Each stage has an arbitrary set of eligible programs; the rule selects the eligible program
minimising score = d + (number of past selections), ties broken lexicographically, and
increments its count.
Lemma checked: for every program P and every value D, the number of stages at which P is
eligible, has score exactly D and is NOT selected is at most
    sum over programs Q != P with len(Q) <= D of (D - len(Q) + 1).
Consequence: a program eligible infinitely often is selected infinitely often."""
import random, itertools
random.seed(3)
def progs(maxlen):
    return ["".join(b) for d in range(1, maxlen + 1) for b in itertools.product("01", repeat=d)]
worst = 0.0; runs = 0
for trial in range(300):
    maxlen = random.choice([3, 4, 5]); stages = random.choice([200, 600, 2000])
    P = progs(maxlen)
    prob = {q: random.choice([0.02, 0.1, 0.5, 0.9, 1.0]) for q in P}
    cnt = {q: 0 for q in P}
    losses = {}                                   # (program, D) -> stages lost at score D
    for n in range(1, stages + 1):
        elig = [q for q in P if len(q) <= n and random.random() < prob[q]]
        if not elig: continue
        sel = min(elig, key=lambda q: (len(q) + cnt[q], q))
        for q in elig:
            if q != sel:
                D = len(q) + cnt[q]
                losses[(q, D)] = losses.get((q, D), 0) + 1
                # the selected program had score <= D at this moment
                assert len(sel) + cnt[sel] <= D
        cnt[sel] += 1
    for (q, D), lost in losses.items():
        bound = sum(D - len(x) + 1 for x in P if x != q and len(x) <= D)
        assert lost <= bound, (q, D, lost, bound)
        worst = max(worst, lost / bound)
    runs += 1
print(f"{runs} random runs: the charging bound held in every case (largest lost/bound = {worst:.3f})")
