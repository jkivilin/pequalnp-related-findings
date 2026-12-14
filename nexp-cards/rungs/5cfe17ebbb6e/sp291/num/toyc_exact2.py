#!/usr/bin/env python3
"""Exhaustive search for the one-bit-window adversary in the toy model (N = 6, r = 2, z = 2), with pruning.

Same problem as toyc_exact.py. Extra pruning from a counting argument: a point with i = t serves its two
neighbours across window t, there are 64 points and every X needs service from two different windows, so
every X is served in exactly two windows and exactly once in each. The same holds for j. In terms of the
4-cycles of a window (x, x+e, x+e+e', x+e'): each diagonal holds at most one point with i = t (and at most
one with j = t), and every point has exactly two of its three opposite diagonals marked, for i and for j.
Self-contained; run with python3 -I.
"""
import itertools, sys
sys.setrecursionlimit(10000)
PERMS = list(itertools.permutations(range(3)))
PAIRS = [(a, b) for a in range(6) for b in range(a + 1, 6) if a // 2 != b // 2]
f = [None] * 64
def diag(x, t):
    """(window, cycle, diagonal) of x; the diagonal is the parity of x in window t."""
    lo = (x >> (2 * t)) & 3
    return (t, x & ~(3 << (2 * t)), (lo ^ (lo >> 1)) & 1)
def members(t, cyc, d):
    return [cyc | (lo << (2 * t)) for lo in range(4) if ((lo ^ (lo >> 1)) & 1) == d]
cnt = [dict(), dict()]      # cnt[c][(t, cyc, d)] = number of assigned points on the diagonal with f[.][c] = t
def mark_state(c, key):
    """1 = marked, 0 = certainly unmarked, None = open."""
    if cnt[c].get(key, 0) >= 1: return 1
    if all(f[m] is not None for m in members(*key)): return 0
    return None
def serve_ok(x):
    for c in (0, 1):
        yes = 0; open_ = 0
        for t in range(3):
            tt, cyc, d = diag(x, t)
            st = mark_state(c, (tt, cyc, 1 - d))
            if st == 1: yes += 1
            elif st is None: open_ += 1
        if yes > 2 or yes + open_ < 2: return False
    return True
def partial_ok(X):
    for kind in (1, 2):
        c = 0 if kind == 1 else 1
        d = 1 - c
        good = False
        for a, b in PAIRS:
            u, v = a // 2, b // 2
            w = 3 - u - v
            fa, fb, fab = f[X ^ (1 << a)], f[X ^ (1 << b)], f[X ^ (1 << a) ^ (1 << b)]
            if (fa is None or fa[c] == u) and (fb is None or fb[c] == v) and (fab is None or fab[d] == w):
                good = True; break
        if not good: return False
    return True
def pts(X):
    s = set()
    for a, b in PAIRS: s |= {X ^ (1 << a), X ^ (1 << b), X ^ (1 << a) ^ (1 << b)}
    return s
touch = {x: [X for X in range(64) if x in pts(X)] for x in range(64)}
near = {x: sorted({m for t in range(3) for m in members(diag(x, t)[0], diag(x, t)[1], 1 - diag(x, t)[2])} |
                  {m for t in range(3) for m in members(*diag(x, t))}) for x in range(64)}
nodes = 0
def dfs(n):
    global nodes
    if n == 64: return True
    x = n
    for p in PERMS:
        nodes += 1
        ki, kj = diag(x, p[0]), diag(x, p[1])
        if cnt[0].get(ki, 0) or cnt[1].get(kj, 0): continue
        f[x] = p
        cnt[0][ki] = 1; cnt[1][kj] = 1
        if all(serve_ok(u) for u in near[x]) and all(partial_ok(X) for X in touch[x]):
            if dfs(n + 1): return True
        del cnt[0][ki]; del cnt[1][kj]
        f[x] = None
    return False
found = dfs(0)
print("solution found:", found, "search nodes:", nodes)
if found: print("assignment (i,j,k) per x1:", f)
