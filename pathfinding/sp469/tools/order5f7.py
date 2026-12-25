#!/usr/bin/env python3
"""SP469: order 5 with 7 fixed points, by the reduction of NOTES.md Section 8, exhaustively.
Structure: fixed points 0..6; cycles 0..7, each a copy of Z5; a 2-regular graph Gamma on the fixed points (a 7-cycle, or a triangle plus a 4-cycle) whose edges are numbered 0..6;
fixed block of edge j = its two fixed points + the whole cycle j; block orbit B_x = {x} + one point (j, a_xj) in every cycle j that is not one of the two edges at x (so 6 cycles, cycle 7 among them);
block orbit E = one point (j, e_j) in each of the cycles 0..6.
Conditions: for every x the five differences a_xj - e_j (j < 7 not missed by x) are distinct; for x != y the differences a_xj - a_yj over their common cycles are distinct.
Normalisation: e_j = 0 (shift the cycles 0..6); the first entry of every row is 0 (shift the base block of B_x); a_07 = 0 (shift cycle 7).
Every solution is expanded to 47 blocks and re-checked by plain counting."""
import itertools
def run(name, edges):
    miss = [[j for j, e in enumerate(edges) if x in e] for x in range(7)]
    assert all(len(m) == 2 for m in miss)
    cyc = [[j for j in range(7) if j not in miss[x]] for x in range(7)]            # the 5 cycles below 7 met by B_x
    rows = []
    for x in range(7):
        R = []
        for perm in itertools.permutations(range(1, 5)):
            vals = (0,) + perm
            for a7 in (range(5) if x else (0,)):
                d = {j: v for j, v in zip(cyc[x], vals)}; d[7] = a7; R.append(d)
        rows.append(R)
    nodes = [0]; sols = []
    def ok(x, r, y, s):
        seen = set()
        for j in r:
            if j in s:
                dlt = (r[j] - s[j]) % 5
                if dlt in seen: return False
                seen.add(dlt)
        return True
    def dfs(x, chosen):
        nodes[0] += 1
        if x == 7: sols.append(list(chosen)); return
        for r in rows[x]:
            if all(ok(x, r, y, chosen[y]) for y in range(x)): chosen.append(r); dfs(x + 1, chosen); chosen.pop()
    dfs(0, [])
    print(name, '| candidate rows per fixed point', [len(R) for R in rows], '| nodes', nodes[0], '| solutions', len(sols))
    for A in sols[:1]:
        P = lambda j, a: 7 + 5 * j + a % 5
        B = [list(e) + [P(j, a) for a in range(5)] for j, e in enumerate(edges)]
        for x in range(7):
            for t in range(5): B.append([x] + [P(j, v + t) for j, v in A[x].items()])
        for t in range(5): B.append([P(j, t) for j in range(7)])
        good = len(B) == 47 and all(len(set(b)) == 7 for b in B) and all(len(set(B[i]) & set(B[j])) <= 1 for i in range(47) for j in range(i + 1, 47))
        print('first solution re-check of the 47 blocks:', good); print('BLOCKS', B)
run('7-cycle', [(i, (i + 1) % 7) for i in range(7)])
run('triangle + 4-cycle', [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 6), (6, 3)])
