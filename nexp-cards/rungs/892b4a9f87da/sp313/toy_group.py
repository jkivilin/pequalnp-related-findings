#!/usr/bin/env python3
"""Toy version of the one-group question on 892b4a9f87da. Self-contained: python3 -I toy_group.py

Model. A g x u Boolean matrix. A row is ELIGIBLE if it has at most b zeros. q adaptive tests; a test is an
OR of terms, a term fixes at most w cells (to 0 or 1). After the q answers the decoder, knowing the answers
and a row index i, names L columns; it must name a column holding a one whenever row i is eligible.
(So the decoder's advice and probes are folded into "L candidate columns"; probes in other rows are not
modelled: this weakens the decoder.)  PROMISE variant: only matrices with at most one eligible row.
Output: the least q (up to QMAX) for which a strategy exists, by exhaustive search over all tests.
"""
import sys, itertools, time
QMAX = 4; CAP = 300000

def solve(g, u, b, L, w, promise, tlimit):
    t0 = time.time()
    cells = g * u; N = 1 << cells
    elig = lambda M, i: bin((M >> (i * u)) & ((1 << u) - 1)).count("1") >= u - b
    mats = [M for M in range(N) if not promise or sum(elig(M, i) for i in range(g)) <= 1]
    idx = {M: k for k, M in enumerate(mats)}; FULL = (1 << len(mats)) - 1
    # need[i][C] = matrices (as a bit set) on which row i is eligible and zero on all columns of C
    colsets = list(itertools.combinations(range(u), L))
    need = [[sum(1 << idx[M] for M in mats if elig(M, i) and all(not (M >> (i * u + c)) & 1 for c in C))
             for C in colsets] for i in range(g)]
    def good(S): return all(any(S & m == 0 for m in row) for row in need)
    # all tests: closure under OR of the term sets
    terms = set()
    for k in range(1, w + 1):
        for cs in itertools.combinations(range(cells), k):
            for vals in itertools.product((0, 1), repeat=k):
                terms.add(sum(1 << idx[M] for M in mats if all(((M >> c) & 1) == v for c, v in zip(cs, vals))))
    tests = {0}; frontier = [0]
    while frontier:
        nxt = []
        for f in frontier:
            for t in terms:
                x = f | t
                if x not in tests:
                    tests.add(x); nxt.append(x)
                    if len(tests) > CAP: return "tests>%d" % CAP, len(mats), len(tests)
        frontier = nxt
    tests = sorted(tests); memo = {}
    def win(S, q):
        if good(S): return True
        if q == 0: return False
        key = (S, q)
        if key in memo: return memo[key]
        if time.time() - t0 > tlimit: raise TimeoutError
        seen = set(); res = False
        for t in tests:
            y = S & t
            if y == 0 or y == S or y in seen: continue
            seen.add(y)
            if win(y, q - 1) and win(S & ~t, q - 1): res = True; break
        memo[key] = res; return res
    for q in range(QMAX + 1):
        try:
            if win(FULL, q): return q, len(mats), len(tests)
        except TimeoutError:
            return "undecided at q=%d (time limit; no strategy with fewer tests)" % q, len(mats), len(tests)
    return ">%d" % QMAX, len(mats), len(tests)

cases = [(2,2,1,1,1),(2,3,1,1,1),(2,3,1,1,2),(3,2,1,1,1),(3,2,1,1,2),(2,4,1,1,1),(2,4,2,2,1),(3,3,1,1,1),(4,2,1,1,1)]
tl = float(sys.argv[1]) if len(sys.argv) > 1 else 120.0
print("g u b L w promise | least q | matrices | distinct tests | seconds")
for (g, u, b, L, w) in cases:
    for promise in (False, True):
        t0 = time.time(); r = solve(g, u, b, L, w, promise, tl)
        print(g, u, b, L, w, promise, "|", r[0], "|", r[1], "|", r[2], "| %.1f" % (time.time() - t0), flush=True)
