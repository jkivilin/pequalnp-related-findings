#!/usr/bin/env python3
"""Exhaustive search for the one-bit-window adversary in the toy model of toyc.py (N = 6, r = 2, z = 2).

Every x1 gets a permutation (i, j, k) of the windows: i = window where a reaching row must differ from x1,
j = window where it must agree, k = free. A blank (X, Y) has p(Y) = p(X) (type 1) or the complement (type 2),
and the conditions depend on X only:
  T1(X): sites a in window u, b in window v, u != v, with i(X+e_a) = u, i(X+e_b) = v, j(X+e_a+e_b) = third.
  T2(X): sites a in window u, b in window v, u != v, with j(X+e_a) = u, j(X+e_b) = v, i(X+e_a+e_b) = third.
Depth-first search over the 64 points with a check of every constraint whose points are all assigned.
Self-contained; run with python3 -I.
"""
import itertools, sys
sys.setrecursionlimit(10000)
PERMS = list(itertools.permutations(range(3)))
PAIRS = [(a, b) for a in range(6) for b in range(a + 1, 6) if a // 2 != b // 2]
def pts(X):
    s = {X}
    for a, b in PAIRS: s |= {X ^ (1 << a), X ^ (1 << b), X ^ (1 << a) ^ (1 << b)}
    return s
order = list(range(64))
pos = {x: n for n, x in enumerate(order)}
last = {X: max(pos[u] for u in pts(X) if u != X) for X in range(64)}   # constraint X is checkable after this
byLast = {}
for X, l in last.items(): byLast.setdefault(l, []).append(X)
f = [None] * 64
def T(X, kind):
    for a, b in PAIRS:
        u, v = a // 2, b // 2
        w = 3 - u - v
        fa, fb, fab = f[X ^ (1 << a)], f[X ^ (1 << b)], f[X ^ (1 << a) ^ (1 << b)]
        if kind == 1:
            if fa[0] == u and fb[0] == v and fab[1] == w: return True
        else:
            if fa[1] == u and fb[1] == v and fab[0] == w: return True
    return False
def partial_ok(X):
    """Necessary condition with unassigned neighbours treated as free."""
    for kind in (1, 2):
        good = False
        for a, b in PAIRS:
            u, v = a // 2, b // 2
            w = 3 - u - v
            fa, fb, fab = f[X ^ (1 << a)], f[X ^ (1 << b)], f[X ^ (1 << a) ^ (1 << b)]
            c = 0 if kind == 1 else 1
            d = 1 if kind == 1 else 0
            if (fa is None or fa[c] == u) and (fb is None or fb[c] == v) and (fab is None or fab[d] == w):
                good = True; break
        if not good: return False
    return True
touch = {x: [X for X in range(64) if x in pts(X) and x != X] for x in range(64)}
nodes = 0
def dfs(n):
    global nodes
    if n == 64: return True
    x = order[n]
    for p in PERMS:
        nodes += 1
        f[x] = p
        if all(partial_ok(X) for X in touch[x]):
            if dfs(n + 1): return True
    f[x] = None
    return False
found = dfs(0)
print("solution found:", found, "search nodes:", nodes)
if found:
    assert all(T(X, 1) and T(X, 2) for X in range(64))
    print("assignment (i,j,k) per x1:", f)
