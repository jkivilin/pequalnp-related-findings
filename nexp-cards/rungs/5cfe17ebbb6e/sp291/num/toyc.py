#!/usr/bin/env python3
"""Toy model (N = 6, r = 2, one palette, z = 2) restricted to the one-bit-window adversary (class C).

Sites 0..5, windows {0,1}, {2,3}, {4,5}; H has columns 01,01,10,10,11,11. p(v) in {0,1}^3 are the window
parities. The adversary fixes for every x1 a pair (i, k) of windows: rows Y may reach x1 only if
p_i(Y) != p_i(x1) and p_j(Y) = p_j(x1) for the third window j (window k is free). Then y tags on a window
where y1 has the wrong bit defeat every pair. Each blank (X, Y) needs an x set G = {site in window u,
site in window v}, u != v, all of whose three moves lead to x1 that admit row Y.

The script searches for such an assignment (min-conflicts), and if one is found verifies it with the
general criterion: for every x1 and every y1 of its syndrome some 2-set of y sites hits y1 + Y for all rows
Y reaching x1. Self-contained; run with python3 -I.
"""
import itertools, random, sys
N = 6
cols = [1, 1, 2, 2, 3, 3]
def syn(v):
    s = 0
    for j in range(N):
        if v >> j & 1: s ^= cols[j]
    return s
def par(v): return ((v ^ (v >> 1)) & 1, ((v >> 2) ^ (v >> 3)) & 1, ((v >> 4) ^ (v >> 5)) & 1)
S = [syn(v) for v in range(64)]
P = [par(v) for v in range(64)]
OPT = [(i, k) for i in range(3) for k in range(3) if i != k]
def admits(x1, f, Y):
    i, k = f
    j = 3 - i - k
    return P[Y][i] != P[x1][i] and P[Y][j] == P[x1][j]
GS = [(a, b) for a in range(N) for b in range(a + 1, N) if a // 2 != b // 2]
blanks = [(X, Y) for X in range(64) for Y in range(64) if S[X] == S[Y]]
def ok_blank(X, Y, f):
    for a, b in GS:
        if all(admits(X ^ m, f[X ^ m], Y) for m in (1 << a, 1 << b, (1 << a) | (1 << b))): return (a, b)
    return None
def search(seed, iters):
    rng = random.Random(seed)
    f = [rng.choice(OPT) for _ in range(64)]
    def cost(): return sum(1 for (X, Y) in blanks if ok_blank(X, Y, f) is None)
    cur = cost()
    for it in range(iters):
        if cur == 0: break
        x = rng.randrange(64)
        old = f[x]
        f[x] = rng.choice(OPT)
        c = cost()
        if c <= cur or rng.random() < 0.01: cur = c
        else: f[x] = old
    return cur, f
def verify(f):
    reach = [set() for _ in range(64)]
    for (X, Y) in blanks:
        g = ok_blank(X, Y, f)
        assert g is not None
        a, b = g
        for m in (1 << a, 1 << b, (1 << a) | (1 << b)): reach[X ^ m].add(Y)
    Z2 = [(1 << a) | (1 << b) for a in range(N) for b in range(a + 1, N)]
    for x1 in range(64):
        for y1 in range(64):
            if S[y1] != S[x1]: continue
            if not any(all((y1 ^ Y) & Z for Y in reach[x1]) for Z in Z2): return False, reach
    return True, reach
best = None
for seed in range(int(sys.argv[1])):
    c, f = search(seed, int(sys.argv[2]))
    if best is None or c < best[0]: best = (c, f)
    if c == 0: break
c, f = best
print("blanks without an admissible x set:", c, "of", len(blanks))
if c == 0:
    okv, reach = verify(f)
    print("general check (every y1 separated by a 2-set from all rows reaching x1):", okv)
    sz = sorted(len(r) for r in reach)
    print("rows reaching x1: min", sz[0], "max", sz[-1], "of 48")
    print("assignment (i,k) per x1:", f)
