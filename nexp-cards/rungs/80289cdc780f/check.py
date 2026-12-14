#!/usr/bin/env python3
"""Project 270 rung 29, card 80289cdc780f (self-contained; python3 -I check.py).
Columns with arbitrary supports A_j and positive feasible demands q_j; answers are nonempty; R serves j iff R is
inside A_j and |R| >= q_j.  D = a smallest set of columns whose removal leaves the supports pairwise nested or
disjoint (k = |D|).  The tree programme of the card: on the inclusion forest of the remaining supports keep, per
node, the table  (set S of exceptional columns served below or at the node, largest answer size q) -> least cost.
Merging two tables combines disjoint S, takes the larger q and adds costs; a node may add ONE local group (itself
with a set Y of unused exceptional columns, answer = its support intersected with theirs); the node must end with
q >= its demand.  Exceptional columns left over are covered by groups of their own.
The script compares the result with a brute-force optimum and counts the table operations against 3^k."""
import itertools, random
pc = lambda x: bin(x).count("1")
INF = 10 ** 6
def brute(A, q):
    n = len(A); inter = [0] * (1 << n); inter[0] = -1; mx = [0] * (1 << n); feas = [False] * (1 << n)
    for G in range(1, 1 << n):
        low = (G & -G).bit_length() - 1; prev = inter[G & (G - 1)]
        inter[G] = A[low] if prev == -1 else prev & A[low]; mx[G] = max(mx[G & (G - 1)], q[low])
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
def min_cover(n, A):
    edges = [(i, j) for i, j in itertools.combinations(range(n), 2) if crossing(A[i], A[j])]
    for k in range(n + 1):
        for D in itertools.combinations(range(n), k):
            s = set(D)
            if all(i in s or j in s for i, j in edges): return list(D)
ops = 0
def tree(A, q, full):
    global ops
    n = len(A); D = min_cover(n, A); k = len(D); Dset = set(D)
    interD = [full] * (1 << k); mxD = [0] * (1 << k)
    for Y in range(1, 1 << k):
        low = (Y & -Y).bit_length() - 1
        interD[Y] = interD[Y & (Y - 1)] & A[D[low]]; mxD[Y] = max(mxD[Y & (Y - 1)], q[D[low]])
    g = [INF] * (1 << k); g[0] = 0
    for S in range(1, 1 << k):
        low = S & -S; rest = S ^ low; T = rest
        while True:
            Y = T | low; ops += 1
            if pc(interD[Y]) >= mxD[Y] and g[S ^ Y] + 1 < g[S]: g[S] = g[S ^ Y] + 1
            if T == 0: break
            T = (T - 1) & rest
    dem = {}
    for j in range(n):
        if j not in Dset: dem[A[j]] = max(dem.get(A[j], 0), q[j])
    nodes = sorted(dem, key=pc); parent = {}
    for V in nodes:
        sup = [U for U in nodes if U != V and V & ~U == 0]
        parent[V] = min(sup, key=pc) if sup else None
    children = {V: [] for V in nodes}; roots = []
    for V in nodes: (children[parent[V]] if parent[V] is not None else roots).append(V)
    def merge(t1, t2):
        global ops
        out = {}
        for (S1, q1), c1 in t1.items():
            for (S2, q2), c2 in t2.items():
                if S1 & S2: continue
                ops += 1
                key = (S1 | S2, max(q1, q2))
                if c1 + c2 < out.get(key, INF): out[key] = c1 + c2
        return out
    def dp(V):
        global ops
        t = {(0, -1): 0}
        for U in children[V]: t = merge(t, dp(U))
        out = dict(t); allD = (1 << k) - 1
        for (S, qq), c in t.items():
            rest = allD ^ S; Y = rest
            while True:
                R = V & interD[Y]; s = pc(R); ops += 1
                if s >= 1 and s >= mxD[Y]:
                    key = (S | Y, max(qq, s))
                    if c + 1 < out.get(key, INF): out[key] = c + 1
                if Y == 0: break
                Y = (Y - 1) & rest
        return {key: c for key, c in out.items() if key[1] >= dem[V]}
    t = {(0, -1): 0}
    for V in roots: t = merge(t, dp(V))
    best = min((c + g[((1 << k) - 1) ^ S] for (S, qq), c in t.items()), default=INF)
    return best, k
rng = random.Random(31); bad = 0; cnt = 0; hist = {}; worst = 0.0
for _ in range(4000):
    n = rng.randint(1, 9); ground = rng.randint(1, 7); full = (1 << ground) - 1
    style = rng.choice(("random", "nearlam", "nearlam"))
    if style == "random":
        A = [rng.randint(1, full) for _ in range(n)]
    else:                                         # a laminar base with a few arbitrary supports mixed in
        fam = []
        def rec(S, depth):
            fam.append(S)
            if len(S) >= 2 and depth < 5:
                c = rng.randint(1, len(S) - 1)
                if rng.random() < 0.9: rec(S[:c], depth + 1)
                if rng.random() < 0.9: rec(S[c:], depth + 1)
        rec(list(range(ground)), 0)
        A = [sum(1 << x for x in rng.choice(fam)) if rng.random() < 0.75 else rng.randint(1, full) for _ in range(n)]
    q = [rng.randint(1, pc(a)) for a in A]
    ops = 0; t, k = tree(A, q, full); b = brute(A, q)
    cnt += 1; hist[k] = hist.get(k, 0) + 1
    worst = max(worst, ops / (3 ** k * (n + 1) ** 3))
    if t != b: bad += 1; print("MISMATCH", A, q, t, b)
print(f"{cnt} random instances (up to 9 columns, general supports, positive feasible demands): tree programme differs "
      f"from brute force in {bad}; sizes k of the deletion set: {dict(sorted(hist.items()))}")
print(f"largest (table operations) / (3^k * (n+1)^3) over all instances: {worst:.3f}")
