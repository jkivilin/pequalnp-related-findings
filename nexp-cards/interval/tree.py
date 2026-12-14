#!/usr/bin/env python3
"""Project 269, card c2d92eb0050f (self-contained; python3 -I tree.py).
Triangular verifier at error e: column j has support A_j inside {j..m-1} and demand d_j = max(0, m-j-e); an answer
R serves j iff R is inside A_j and |R| >= d_j.  OPT = fewest answers serving all columns.
This script implements, in the plain (no fast convolution) form, the inclusion-tree dynamic programme described in
the card's thread (state at a tree node: set S of exceptional columns already served, largest purchased answer
size q, cost c) on top of a minimum deletion set D found as a minimum vertex cover of the crossing pairs, with the
two-branch treatment of empty answers, and compares its value with a brute-force optimum over all partitions.
It also checks the gadget of the thread's objection (supports {1,2,3,5} and {1,4,7} as ordinary nodes)."""
import itertools, random, sys
pc = lambda x: bin(x).count("1")
INF = 10 ** 6
def brute(A, d, m):
    n = len(A); inter = [0] * (1 << n); inter[0] = (1 << m) - 1; mx = [0] * (1 << n); feas = [False] * (1 << n)
    for G in range(1, 1 << n):
        low = (G & -G).bit_length() - 1
        inter[G] = inter[G & (G - 1)] & A[low]; mx[G] = max(mx[G & (G - 1)], d[low])
        feas[G] = pc(inter[G]) >= mx[G]
    f = [INF] * (1 << n); f[0] = 0
    for S in range(1, 1 << n):
        low = S & -S; rest = S ^ low; T = rest
        while True:
            G = T | low
            if feas[G] and f[S ^ G] + 1 < f[S]: f[S] = f[S ^ G] + 1
            if T == 0: break
            T = (T - 1) & rest
    return f[(1 << n) - 1]
def crossing(a, b): return (a & b) != 0 and (a & ~b) != 0 and (b & ~a) != 0
def min_cover(cols, A):
    edges = [(i, j) for i, j in itertools.combinations(cols, 2) if crossing(A[i], A[j])]
    for k in range(len(cols) + 1):
        for D in itertools.combinations(cols, k):
            s = set(D)
            if all(i in s or j in s for i, j in edges): return list(D)
def solve_nonempty(cols, A, d, m):
    """Fewest nonempty answers serving the columns in cols (all demands >= 1), by the tree programme."""
    if not cols: return 0, 0
    if any(pc(A[j]) < d[j] for j in cols): return INF, 0
    D = min_cover(cols, A); k = len(D); Dset = set(D)
    full = (1 << m) - 1
    interD = [full] * (1 << k); mxD = [0] * (1 << k)
    for Y in range(1, 1 << k):
        low = (Y & -Y).bit_length() - 1
        interD[Y] = interD[Y & (Y - 1)] & A[D[low]]; mxD[Y] = max(mxD[Y & (Y - 1)], d[D[low]])
    # exception-only groups
    g = [INF] * (1 << k); g[0] = 0
    for S in range(1, 1 << k):
        low = S & -S; rest = S ^ low; T = rest
        while True:
            Y = T | low
            if pc(interD[Y]) >= mxD[Y] and g[S ^ Y] + 1 < g[S]: g[S] = g[S ^ Y] + 1
            if T == 0: break
            T = (T - 1) & rest
    dem = {}
    for j in cols:
        if j not in Dset: dem[A[j]] = max(dem.get(A[j], 0), d[j])
    nodes = sorted(dem, key=pc)
    parent = {}
    for V in nodes:
        sup = [U for U in nodes if U != V and V & ~U == 0]
        parent[V] = min(sup, key=pc) if sup else None
    children = {V: [] for V in nodes}; roots = []
    for V in nodes:
        (children[parent[V]] if parent[V] is not None else roots).append(V)
    def merge(t1, t2):
        out = {}
        for (S1, q1), c1 in t1.items():
            for (S2, q2), c2 in t2.items():
                if S1 & S2: continue
                key = (S1 | S2, max(q1, q2))
                if c1 + c2 < out.get(key, INF): out[key] = c1 + c2
        return out
    def dp(V):
        t = {(0, -1): 0}
        for U in children[V]: t = merge(t, dp(U))
        out = dict(t)
        allD = (1 << k) - 1
        for (S, q), c in t.items():
            rest = allD ^ S; Y = rest
            while True:
                R = V & interD[Y]; s = pc(R)
                if s >= 1 and s >= mxD[Y]:
                    key = (S | Y, max(q, s))
                    if c + 1 < out.get(key, INF): out[key] = c + 1
                if Y == 0: break
                Y = (Y - 1) & rest
        return {key: c for key, c in out.items() if key[1] >= dem[V]}
    t = {(0, -1): 0}
    for V in roots: t = merge(t, dp(V))
    best = INF
    for (S, q), c in t.items():
        best = min(best, c + g[((1 << k) - 1) ^ S])
    return best, k
def tree_opt(A, m, e):
    d = [max(0, m - j - e) for j in range(m)]
    cols = list(range(m))
    b1, k1 = solve_nonempty(cols, A, [max(1, x) for x in d], m)
    best = b1; kk = k1
    if any(x == 0 for x in d):
        b2, k2 = solve_nonempty([j for j in cols if d[j] >= 1], A, d, m)
        best = min(best, 1 + b2)
    return best, kk, d
def all_instances(m):
    opts = [[s << j for s in range(1 << (m - j))] for j in range(m)]
    return itertools.product(*opts)
bad = tot = 0; first = None
for m in (1, 2, 3, 4, 5):
    for A in all_instances(m):
        for e in range(m + 1):
            t, k, d = tree_opt(A, m, e); b = brute(A, d, m)
            tot += 1
            if (t >= INF) != (b >= INF) or (t < INF and t != b):
                bad += 1
                if first is None: first = (m, e, A, t, b)
print(f"exhaustive m <= 5: {tot} (instance, e) pairs; tree programme differs from brute force in {bad}")
if first: print("  first difference:", first)
rng = random.Random(11); bad = tot = 0; hist = {}; first = None
for it in range(6000):
    m = rng.randint(6, 10); e = rng.randint(0, m)
    style = rng.choice(("dense", "tails", "blocks", "sparse"))
    A = []
    for j in range(m):
        if style == "dense": a = sum(1 << i for i in range(j, m) if rng.random() < 0.85)
        elif style == "sparse": a = sum(1 << i for i in range(j, m) if rng.random() < 0.5)
        elif style == "tails":
            a = ((1 << m) - 1) ^ ((1 << j) - 1)
            for _ in range(rng.randint(0, 2)): a &= ~(1 << rng.randint(j, m - 1))
        else:
            lo = rng.randint(j, m - 1); hi = rng.randint(lo, m - 1); a = ((1 << (hi + 1)) - 1) ^ ((1 << lo) - 1)
        A.append(a)
    t, k, d = tree_opt(A, m, e); b = brute(A, d, m)
    tot += 1; hist[k] = hist.get(k, 0) + 1
    if (t >= INF) != (b >= INF) or (t < INF and t != b):
        bad += 1
        if first is None: first = (m, e, A, t, b)
print(f"random m = 6..10: {tot} instances; differences {bad}; sizes k of the deletion set (first branch): "
      f"{dict(sorted(hist.items()))}")
if first: print("  first difference:", first)
u = sum(1 << i for i in (1, 2, 3, 5)); w = sum(1 << i for i in (1, 4, 7))
print(f"objection's gadget: supports {{1,2,3,5}} and {{1,4,7}} cross: {crossing(u, w)} "
      f"(so they cannot both be ordinary nodes of a laminar family)")
