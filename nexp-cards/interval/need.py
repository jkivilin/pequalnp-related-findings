#!/usr/bin/env python3
"""Project 269, card 90f4fe32bd3f (self-contained; python3 -I need.py).
Model (from the grandparent 80ec25fba01a): m tests i and m columns j, W(i,j) false for i<j, A_j = {i : W(i,j)}
(a subset of the tail {j..m-1}).  A group G of columns shares one answer vector v; v must be false wherever W(i,j)
is false for a column j of the group; the error of column j is the Hamming distance of v to the tail [j <= i].
(1) need formula: min over admissible v of the worst error in G  ==  (m - min G) - |intersection of A_j|.
(2) consecutiveness: D(e) = fewest groups with all needs <= e, I(e) = the same with groups of consecutive columns.
    Exhaustive over all instances for m = 3, 4, 5: is D(e) < I(e) possible?
(3) the instance asked for: m = 6, e = 3, A_j = tails except test 2 removed at column 0 and test 3 at column 2."""
import itertools, sys
pc = lambda x: bin(x).count("1")
def tail(j, m): return ((1 << m) - 1) ^ ((1 << j) - 1)
def needs(A, m):
    """need[G] for every nonempty column set G (bitmask)."""
    nd = [0] * (1 << m)
    inter = [0] * (1 << m); inter[0] = (1 << m) - 1
    for G in range(1, 1 << m):
        low = (G & -G).bit_length() - 1
        inter[G] = inter[G & (G - 1)] & A[low]
        nd[G] = m - low - pc(inter[G])
    return nd
def D_of(nd, m, e):
    full = (1 << m) - 1; INF = 99; f = [INF] * (1 << m); f[0] = 0; arg = {}
    for S in range(1, 1 << m):
        low = S & -S; rest = S ^ low; T = rest
        while True:
            G = T | low
            if nd[G] <= e and f[S ^ G] + 1 < f[S]: f[S] = f[S ^ G] + 1; arg[S] = G
            if T == 0: break
            T = (T - 1) & rest
    part = []; S = full
    while S and f[full] < INF: part.append(arg[S]); S ^= arg[S]
    return f[full], part
def I_of(nd, m, e):
    INF = 99; g = [INF] * (m + 1); g[0] = 0; arg = [0] * (m + 1)
    for b in range(1, m + 1):
        for a in range(b):
            G = ((1 << b) - 1) ^ ((1 << a) - 1)
            if nd[G] <= e and g[a] + 1 < g[b]: g[b] = g[a] + 1; arg[b] = a
    cuts = []; b = m
    while b and g[m] < INF: cuts.append((arg[b], b - 1)); b = arg[b]
    return g[m], cuts[::-1]
cols = lambda G, m: [j for j in range(m) if G >> j & 1]
def all_instances(m):
    opts = [[s << j for s in range(1 << (m - j))] for j in range(m)]
    return itertools.product(*opts)

# (1) the need formula, by brute force over all admissible vectors
bad = 0; cnt = 0
for m in (2, 3, 4):
    for A in all_instances(m):
        nd = needs(A, m)
        for G in range(1, 1 << m):
            cs = cols(G, m); allowed = (1 << m) - 1
            for j in cs: allowed &= A[j]
            best = min(max(pc(v ^ tail(j, m)) for j in cs)
                       for v in range(1 << m) if v & ~allowed == 0)
            cnt += 1; bad += best != nd[G]
print(f"(1) need formula: {cnt} (instance, group) pairs for m = 2, 3, 4, all admissible vectors: mismatches {bad}")

# (2) consecutiveness
first = None
for m in (3, 4, 5):
    tot = gap = 0; ex = None
    for A in all_instances(m):
        nd = needs(A, m)
        for e in range(m):
            d, part = D_of(nd, m, e)
            if d >= 99: continue
            i, cuts = I_of(nd, m, e); tot += 1
            if d < i:
                gap += 1
                if ex is None: ex = (A, e, d, i, part, cuts)
    print(f"(2) m = {m}: feasible (instance, e) pairs {tot}, with D(e) < I(e): {gap}")
    if ex and first is None: first = (m, ex)
if first:
    m, (A, e, d, i, part, cuts) = first
    print(f"    smallest example: m = {m}, e = {e}, A = {[cols(a, m) for a in A]}")
    nd = needs(A, m)
    print(f"    D(e) = {d} with groups {[(cols(G, m), 'need %d' % nd[G]) for G in part]}; I(e) = {i} with intervals {cuts}")
    for a in range(m):
        for b in range(a + 1, m + 1):
            G = ((1 << b) - 1) ^ ((1 << a) - 1)
            print(f"      interval {a}..{b-1}: need {nd[G]}", end=";")
    print()

# (3) the requested instance
m = 6; A = [tail(j, m) for j in range(m)]; A[0] &= ~(1 << 2); A[2] &= ~(1 << 3)
nd = needs(A, m)
print(f"(3) m = 6, A = {[cols(a, m) for a in A]}")
for e in range(m):
    d, part = D_of(nd, m, e); i, cuts = I_of(nd, m, e)
    print(f"    e = {e}: D = {d if d < 99 else 'infeasible'} {[cols(G, m) for G in part]}  I = {i if i < 99 else 'infeasible'} {cuts}")
# for each number of groups K: the least worst need over all groupings and over interval groupings
import functools
def best_worst(K, interval):
    best = 99
    def rec(S, k, cur):
        nonlocal best
        if S == 0:
            best = min(best, cur); return
        if k == 0 or cur >= best: return
        low = S & -S; rest = S ^ low; T = rest
        while True:
            G = T | low
            ok = True
            if interval:
                c = cols(G, m); ok = c[-1] - c[0] + 1 == len(c)
            if ok: rec(S ^ G, k - 1, max(cur, nd[G]))
            if T == 0: break
            T = (T - 1) & rest
    rec((1 << m) - 1, K, 0); return best
print("    least worst need with K groups (any grouping / consecutive only):",
      [(K, best_worst(K, False), best_worst(K, True)) for K in range(1, 7)])
