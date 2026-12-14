#!/usr/bin/env python3
"""Project 270 rung 28, card 681824ce4a87 (self-contained; python3 -I check.py).
Columns j with supports A_j (subsets of a ground set, pairwise nested or disjoint) and demands q_j; an answer R serves
j iff R is inside A_j and |R| >= q_j.  OPT = fewest answers serving all columns.
(1) positive feasible demands: OPT == largest family of pairwise incompatible columns (i, j compatible iff one answer
    serves both, i.e. |A_i & A_j| >= max(q_i, q_j)).
(2) zero demands allowed: OPT == min( OPT with every zero raised to one [infeasible if some such support is empty],
    1 + OPT after dropping the zero-demand columns ).
Brute force over partitions (subset dynamic programme), random laminar families."""
import random, itertools
pc = lambda x: bin(x).count("1")
INF = 10 ** 6
def opt(A, q):
    n = len(A)
    if n == 0: return 0
    inter = [0] * (1 << n); inter[0] = -1; mx = [0] * (1 << n); feas = [False] * (1 << n)
    for G in range(1, 1 << n):
        low = (G & -G).bit_length() - 1
        prev = inter[G & (G - 1)]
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
def alpha(A, q):
    n = len(A); best = 0
    comp = [[pc(A[i] & A[j]) >= max(q[i], q[j]) for j in range(n)] for i in range(n)]
    for S in range(1 << n):
        js = [j for j in range(n) if S >> j & 1]
        if len(js) > best and all(not comp[a][b] for a, b in itertools.combinations(js, 2)): best = len(js)
    return best
def laminar(rng, ground, n):
    """n supports (repetitions allowed) drawn from ONE recursively split family, so any two are nested or disjoint."""
    fam = []
    def rec(S, depth):
        fam.append(S)
        if len(S) >= 2 and depth < 5:
            k = rng.randint(1, len(S) - 1)
            if rng.random() < 0.85: rec(S[:k], depth + 1)
            if rng.random() < 0.85: rec(S[k:], depth + 1)
    rec(list(range(ground)), 0)
    A = [sum(1 << x for x in rng.choice(fam)) for _ in range(n)]
    assert all((x & y) == 0 or (x & y) == x or (x & y) == y for x in A for y in A)
    return A
rng = random.Random(21); bad1 = bad2 = 0; c1 = c2 = 0; branch = {"raise": 0, "empty": 0, "tie": 0}
for _ in range(3000):
    n = rng.randint(1, 9); ground = rng.randint(1, 8); A = laminar(rng, ground, n)
    q = [rng.randint(1, max(1, pc(a))) for a in A]
    c1 += 1; bad1 += opt(A, q) != alpha(A, q)
    # zero demands: also allow empty supports for zero-demand columns
    q0 = [0 if rng.random() < 0.4 else x for x in q]
    A0 = [0 if (q0[j] == 0 and rng.random() < 0.15) else A[j] for j in range(n)]
    true = opt(A0, q0)
    zeros = [j for j in range(n) if q0[j] == 0]
    if zeros:
        r1 = INF if any(A0[j] == 0 for j in zeros) else opt(A0, [max(1, x) for x in q0])
        keep = [j for j in range(n) if q0[j] > 0]
        r2 = 1 + opt([A0[j] for j in keep], [q0[j] for j in keep])
        c2 += 1; bad2 += true != min(r1, r2)
        branch["raise" if r1 < r2 else "empty" if r2 < r1 else "tie"] += 1
print(f"(1) {c1} random laminar instances with positive feasible demands (up to 9 columns, laminarity asserted): OPT != largest incompatible family in {bad1}")
print(f"(2) {c2} instances with zero demands: OPT != min(raise zeros, 1 + drop zeros) in {bad2}; strictly cheaper branch: {branch}")
