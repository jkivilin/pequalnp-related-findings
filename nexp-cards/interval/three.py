#!/usr/bin/env python3
"""Project 268, interval family (self-contained): structured random search for THREE-label instances with many
forced intervals.  Same model as two.py.  Three labels with answers S_0, S_1, S_2 are planted (so D(e) <= 3); the
script checks that no partition into two groups is feasible at error e (so D(e) = 3 exactly), computes the gap d and
I(e+s) (greedy), and reports the largest I(e+s) per (d, s) against the proved bound 3 + (d - s)."""
import random, sys, time
random.seed(2683); t0 = time.time(); best = {}; wit = {}; budget = float(sys.argv[1]) if len(sys.argv) > 1 else 100
def pc(x): return bin(x).count("1")
tried = 0
while time.time() - t0 < budget:
    m = random.randint(8, 13); full = (1 << m) - 1; e = random.randint(2, m - 2)
    a2 = random.randint(1, m - 3); a3 = random.randint(a2 + 1, m - 1)
    lab = [0] * a2 + [1] + [random.randint(0, 1) for _ in range(a3 - a2 - 1)] + [2] + [random.randint(0, 2) for _ in range(m - a3 - 1)]
    mins = (0, a2, a3); lasts = [max(j for j in range(m) if lab[j] == L) for L in range(3)]; S = []; ok = True
    for L in range(3):
        pool = list(range(lasts[L], m)); size = max(0, m - mins[L] - e)
        if size > len(pool): ok = False; break
        S.append(sum(1 << b for b in random.sample(pool, random.randint(size, min(len(pool), size + 1)))))
    if not ok: continue
    dens = random.choice((0.0, 0.05, 0.2, 0.5))
    A = [(S[lab[j]] | sum(1 << b for b in range(j, m) if random.random() < dens)) for j in range(m)]
    tried += 1
    inter = [[0] * m for _ in range(m)]; d = 0
    for x in range(m):
        cur = full
        for y in range(x, m):
            cur &= A[y]; inter[x][y] = cur; d = max(d, pc(A[x] & A[y]) - pc(cur))
    res = {}
    for s in range(0, d + 1):
        lim = e + s; cnt = 0; x = 0; bad = False
        while x < m:
            if (m - x) - pc(inter[x][x]) > lim: bad = True; break
            y = x
            while y + 1 < m and (m - x) - pc(inter[x][y + 1]) <= lim: y += 1
            cnt += 1; x = y + 1
        if not bad: res[s] = cnt
    if not any(res.get(s, 0) > best.get((d, s), 0) for s in res): continue
    # D(e) = 3 exactly?  no feasible partition into at most two groups
    def need(mask):
        cur = full; lo = None
        for j in range(m):
            if (mask >> j) & 1:
                cur &= A[j]
                if lo is None: lo = j
        return (m - lo) - pc(cur)
    two_ok = need(full) <= e
    if not two_ok:
        for G in range(1, 1 << (m - 1)):
            g = (G << 1) | 1                       # contains column 0, proper subset
            if g == full: continue
            if need(g) <= e and need(full ^ g) <= e: two_ok = True; break
    if two_ok: continue
    for s in res:
        if res[s] > best.get((d, s), 0): best[(d, s)] = res[s]; wit[(d, s)] = (m, e, [format(v, "x") for v in A])
print(f"{tried} planted instances tried")
for (d, s) in sorted(best):
    if d >= 1 and s <= 1: print(f"d = {d}, s = {s}: largest I(e+s) = {best[(d, s)]} with D(e) = 3 (proved bound 3 + (d - s) = {3 + d - s})" + (f"   m, e, A = {wit[(d, s)]}" if best[(d, s)] >= 6 else ""))
