#!/usr/bin/env python3
"""Project 268, interval family (self-contained): structured random search for two-label instances (D(e) = 2 by
construction) with many forced intervals.  Columns 0..m-1, supports A_j inside {j..m-1}; need(G) = (m - min G) -
|intersection of A_j over G|.  Builds two labels with answers S_X, S_Y, sets A_j = (answer of j's label) plus random
extra elements, then computes the gap d, checks that one group does not suffice at error e, and computes I(e+s)
(greedy is optimal for intervals).  Reports the largest I(e+s) found per (d, s) against the bound 2 + (d - s)."""
import random, sys, time
random.seed(268); t0 = time.time(); best = {}; wit = {}
def pcount(x): return bin(x).count("1")
while time.time() - t0 < float(sys.argv[1]) if len(sys.argv) > 1 else 100:
    m = random.randint(7, 12); full = (1 << m) - 1
    a = random.randint(1, m - 2); lab = [0] * a + [1] + [random.randint(0, 1) for _ in range(m - a - 1)]
    e = random.randint(1, m - 1)
    mins = (0, a); lasts = (max(j for j in range(m) if lab[j] == 0), max(j for j in range(m) if lab[j] == 1)); S = []
    ok = True
    for L in (0, 1):
        pool = list(range(lasts[L], m)); size = max(0, m - mins[L] - e)
        if size > len(pool): ok = False; break
        k = random.randint(size, min(len(pool), size + 1)); S.append(sum(1 << b for b in random.sample(pool, k)))
    if not ok: continue
    dens = random.choice((0.0, 0.1, 0.3, 0.6))
    A = [(S[lab[j]] | sum(1 << b for b in range(j, m) if random.random() < dens)) for j in range(m)]
    cur = full
    for j in range(m): cur &= A[j]
    if m - pcount(cur) <= e: continue                              # one group suffices: D(e) = 1
    inter = [[0] * m for _ in range(m)]; d = 0
    for x in range(m):
        cur = full
        for y in range(x, m):
            cur &= A[y]; inter[x][y] = cur; d = max(d, pcount(A[x] & A[y]) - pcount(cur))
    for s in range(0, d + 1):
        lim = e + s; cnt = 0; x = 0; bad = False
        while x < m:
            if (m - x) - pcount(inter[x][x]) > lim: bad = True; break
            y = x
            while y + 1 < m and (m - x) - pcount(inter[x][y + 1]) <= lim: y += 1
            cnt += 1; x = y + 1
        if bad: continue
        if cnt > best.get((d, s), 0): best[(d, s)] = cnt; wit[(d, s)] = (m, e, lab[:], [format(v, "x") for v in A])
for (d, s) in sorted(best):
    if d >= 1 and s < d: print(f"d = {d}, s = {s}: largest I(e+s) = {best[(d, s)]} (bound 2 + (d - s) = {2 + d - s})" + (f"   m, e, labels, A = {wit[(d, s)]}" if best[(d, s)] >= 4 else ""))
