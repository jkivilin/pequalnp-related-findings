#!/usr/bin/env python3
"""Project 203 (post 20348444): checks of the asymmetric splice and of the y sampling.

A1  The splice lemma, exhaustively on random small nondeterministic branching programs: for accepting (path, input)
    pairs p1 on (x, y), p2 on (X, Y), a set P of intervals, with equal nodes at the borders of P, such that
    (i) y positions where y != Y are not read by p1 inside P and (ii) x positions where x != X are not read by p2 outside P:
    the hybrid (p1 on P, p2 elsewhere) is an accepting path consistent with (x, Y).  Counts how many of these cases
    violate the two dropped conditions.
A2  The y sampling: columns of small bias, r - 10 draws, a forbidden set of 2/15 of the positions that depends on the
    member: the chance that every draw avoids the set and leaves the span of the earlier draws, against .85^(r-10).
A3  The constants."""
import itertools, random
from math import comb, log2
import numpy as np
random.seed(203); np.random.seed(203)

print("A1")
def h2(p): return -p * log2(p) - (1 - p) * log2(1 - p)
nx = ny = 3; LAY = 8; WIDTH = 3; Lint = 4                         # layered program: 8 test layers, split into 4 intervals of 2
tot = hyb = dropped = 0
for inst in range(40):
    # node (layer, id); each node has 2-3 outgoing edges with a test (side, pos, val)
    edges = {}
    for lay in range(LAY):
        for u in range(WIDTH if lay else 1):
            edges[(lay, u)] = [((random.choice("xy"), random.randrange(3), random.randrange(2)), random.randrange(WIDTH if lay < LAY - 1 else 1)) for _ in range(random.choice((2, 3)))]
    def paths():
        out = []
        def rec(lay, u, tests, nodes):
            if lay == LAY: out.append((tuple(tests), tuple(nodes))); return
            for test, v in edges[(lay, u)]: rec(lay + 1, v, tests + [test], nodes + [v])
        rec(0, 0, [], [0]); return out
    allp = paths()
    def consistent(tests, x, y):
        return all((x if s == "x" else y)[p] == v for s, p, v in tests)
    acc = []
    for tests, nodes in random.sample(allp, min(len(allp), 400)):
        fx = {}; ok = True
        for s, p, v in tests:
            if fx.setdefault((s, p), v) != v: ok = False; break
        if not ok: continue
        for x in itertools.product((0, 1), repeat=3):
            for y in itertools.product((0, 1), repeat=3):
                if consistent(tests, x, y): acc.append((tests, nodes, x, y))
    acc = random.sample(acc, min(len(acc), 160))
    for (t1, n1, x, y), (t2, n2, X, Y) in itertools.product(acc, repeat=2):
        for Pmask in range(1, (1 << Lint) - 1):
            P = [i for i in range(Lint) if (Pmask >> i) & 1]
            # border nodes of P: entry node index 2i, exit node index 2i+2
            if any(n1[2 * i] != n2[2 * i] or n1[2 * i + 2] != n2[2 * i + 2] for i in P): continue
            inP = lambda step: (step // 2) in P
            c1 = all(not (s == "y" and y[p] != Y[p]) for st, (s, p, v) in enumerate(t1) if inP(st))
            c2 = all(not (s == "x" and x[p] != X[p]) for st, (s, p, v) in enumerate(t2) if not inP(st))
            if not (c1 and c2): continue
            tot += 1
            ht = tuple(t1[st] if inP(st) else t2[st] for st in range(LAY))
            hn = [0] + [(n1 if inP(st) else n2)[st + 1] for st in range(LAY)]
            # validity: each step is an edge of the program from the hybrid's current node
            valid = all((ht[st], hn[st + 1]) in edges[(st, hn[st])] for st in range(LAY))
            assert valid and consistent(ht, x, Y); hyb += 1
            d3 = all(not (s == "x" and x[p] != X[p]) for st, (s, p, v) in enumerate(t1) if not inP(st))
            d4 = all(not (s == "y" and y[p] != Y[p]) for st, (s, p, v) in enumerate(t2) if inP(st))
            dropped += not (d3 and d4)
print(f"  40 random programs: {tot} cases (pair of accepting paths, P, matching border nodes, the two conditions): the hybrid is a valid path consistent with (x, Y) in all {hyb}; in {dropped} of them at least one of the two dropped conditions fails")

print("A2")
r = 24; Wn = 6000; trials = 4000; ok = 0
cols = np.random.randint(0, 2, size=(Wn, r)).astype(np.uint8); ints = (cols.astype(np.int64) << np.arange(r)).sum(axis=1)
def in_span(basis, v):
    for b in basis: v = min(v, v ^ b)
    return v == 0
def add(basis, v):
    for b in basis: v = min(v, v ^ b)
    if v: basis.append(v); basis.sort(reverse=True)
for tr in range(trials):
    forb = set(random.sample(range(Wn), (2 * Wn) // 15))          # a fresh forbidden set per member
    basis = []; good = True
    for step in range(r - 10):
        i = random.randrange(Wn)
        if i in forb or in_span(basis, int(ints[i])): good = False; break
        add(basis, int(ints[i]))
    ok += good
print(f"  r = {r}, {Wn} random columns, forbidden set 2/15 (fresh per member), r - 10 = {r - 10} draws: all draws succeed with frequency {ok / trials:.4f}; .85^(r-10) = {0.85 ** (r - 10):.4f}; (13/15)^(r-10) = {(13 / 15) ** (r - 10):.4f}")
assert ok / trials > 0.85 ** (r - 10)

print("A3")
step = 1 - 2 / 15 - 2 ** -10 - 0.004
print(f"  per-draw success >= 1 - 2/15 - 2^-10 - delta = {step:.4f} > .85 (delta < .004)")
print(f"  discards: .011/.04 = {0.011 / 0.04:.3f} W; remaining >= {1 - 0.003 - 0.275:.3f} W; record (H2(.05) + .05) r = {h2(0.05) + 0.05:.4f} r; 3/8 + .34 + log2(1/.85) = {0.375 + 0.34 + log2(1 / 0.85):.4f}")
for k, L in ((2, 64), (1, 16), (3, 100)):
    Q = sum(comb(L, j) for j in range(min(2 * k, L) + 1)); print(f"  k = {k}, L = {L}: unions P: {Q}; delta < {min(0.004, 0.70 / Q):.3e}; codimension of the pigeonholed span <= log2(1/(.70/Q - delta)), at least {log2(Q / 0.70):.1f}")
print(f"  two-sided sampling (no predictor, x also sampled with per-draw success q): needs log2(1/.85) + log2(1/q) + cost/r < 1, i.e. q > {2 ** -(1 - log2(1 / 0.85)):.3f} at cost 0")
