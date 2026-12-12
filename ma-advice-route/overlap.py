#!/usr/bin/env python3
"""Exact checks for project 124 (overlaps of shifted lists).

A list is a multiset of q = 2^n rows of w bits.  For a nonzero shift a,
overlap(a) = number of list positions i (with repeats) such that row_i xor a is in the support.

Part A.  pjscruggs's construction with no spare bits (n = t + 3, w = 2t + 3 = 2n - 3):
rows (x, m x + m^2, label) for eight slopes m in GF(2^t), labels 0,0,0,1,1,2,4,7.
Exact minimum overlap over ALL nonzero shifts, the pair counts by label shift, the number of
sources with several targets, and "no three lines concurrent".
Part B.  Width 2n - 3, small n: search for a set whose minimum overlap is 6 (n = 4, 5).
Part C.  s = n - 1: the counting inequality for all q = 2^n <= 4096 and all d; and, for n = 3
(w = 4, q = 8), EVERY multiset has a nonzero shift of overlap <= 2 (exhaustive).
Part D.  s = n: the two-axes list at width 2n - 2 has every nonzero shift at overlap >= 2."""
import itertools, random, sys
from math import comb

IRR = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}
def gmul(a, b, t):
    r = 0
    for i in range(t):
        if (b >> i) & 1: r ^= a << i
    for i in range(2 * t - 2, t - 1, -1):
        if (r >> i) & 1: r ^= IRR[t] << (i - t)
    return r

LAB = [0, 0, 0, 1, 1, 2, 4, 7]
def construct(t, slopes):
    rows = []
    for m, lab in zip(slopes, LAB):
        m2 = gmul(m, m, t)
        for x in range(1 << t):
            y = gmul(m, x, t) ^ m2
            rows.append((lab << (2 * t)) | (x << t) | y)
    return rows
def overlaps(rows, w):
    S = set(rows)
    return [sum(1 for r in rows if (r ^ a) in S) for a in range(1, 1 << w)]

print("Part A")
pairs = [sum(1 for i in range(8) for j in range(8) if i != j and LAB[i] ^ LAB[j] == z) for z in range(8)]
multi = [sum(1 for i in range(8) if sum(1 for j in range(8) if j != i and LAB[i] ^ LAB[j] == z) >= 2)
         for z in range(8)]
print("  ordered distinct line pairs by label shift:", pairs, " sources with several targets:", multi)
assert pairs == [8, 12, 6, 6, 6, 6, 6, 6] and multi == [3, 5, 1, 1, 1, 1, 1, 1]
random.seed(1)
for t in (3, 4, 5, 6):
    w = 2 * t + 3; n = t + 3
    choices = [list(range(8))] + [random.sample(range(1 << t), 8) for _ in range(3 if t < 6 else 1)]
    if t == 3: choices = [list(range(8))] + [random.sample(range(8), 8) for _ in range(5)]
    mins = []
    for slopes in choices:
        # no three concurrent
        lines = [(m, gmul(m, m, t)) for m in slopes]
        for a, b, c in itertools.combinations(lines, 3):
            assert not any(gmul(a[0], x, t) ^ a[1] == gmul(b[0], x, t) ^ b[1] == gmul(c[0], x, t) ^ c[1]
                           for x in range(1 << t))
        rows = construct(t, slopes)
        assert len(rows) == 1 << n
        rep = len(rows) - len(set(rows))             # same-label lines meet: repeated rows
        ov = overlaps(rows, w)
        byz = [min(ov[a - 1] for a in range(1, 1 << w) if a >> (2 * t) == z) for z in range(8)]
        mins.append((min(ov), byz, rep))
    print(f"  t = {t}, n = {n}, width {w}, q = {1 << n}: minimum overlap over all nonzero shifts, "
          f"per slope choice: {[m[0] for m in mins]}; repeated rows: {[m[2] for m in mins]}; by label shift (first choice): {mins[0][1]}; "
          f"claimed bound 5, threshold q/2^s = 4")
    assert all(m[0] >= 5 for m in mins)

print("Part B")
def search(n, w, target, tries, seed):
    rnd = random.Random(seed); q = 1 << n; N = 1 << w
    best = 0
    for _ in range(tries):
        S = set(rnd.sample(range(N), q))
        cnt = [0] * N
        for x in S:
            for y in S: cnt[x ^ y] += 1
        def score(): return min(cnt[1:])
        cur = score()
        for step in range(40000):
            if cur >= target: return cur, sorted(S)
            x = rnd.choice(tuple(S)); y = rnd.randrange(N)
            if y in S: continue
            for z in S:
                if z != x: cnt[x ^ z] -= 2
            S.remove(x)
            for z in S: cnt[y ^ z] += 2
            S.add(y)
            new = score()
            if new >= cur or rnd.random() < 0.02: cur = new
            else:
                for z in S:
                    if z != y: cnt[y ^ z] -= 2
                S.remove(y)
                for z in S: cnt[x ^ z] += 2
                S.add(x)
        best = max(best, cur)
    return best, None
for n in (4, 5):
    w = 2 * n - 3
    got, S = search(n, w, 6, 30, 7)
    if S:
        ov = overlaps(S, w); assert min(ov) == 6 and len(S) == 1 << n
        print(f"  n = {n}, width {w}: found a set of {1 << n} rows with minimum overlap {min(ov)}: {S}")
    else:
        print(f"  n = {n}, width {w}: search reached only {got}")

print("Part C")
for n in range(3, 13):
    q = 1 << n
    assert all(comb(q - d, 2) + d * (q - d) < 2 * (q * q // 4 - 1) for d in range(q))
print("  C(q-d, 2) + d(q-d) < 2(q^2/4 - 1) for q = 8 .. 4096 and every d  (fails at q = 4: "
      f"{[d for d in range(4) if not comb(4 - d, 2) + d * (4 - d) < 2 * (4 * 4 // 4 - 1)]})")
n, w = 3, 4; q = 8; N = 16; worst = 0; cnt = 0
for H in itertools.combinations_with_replacement(range(N), q):
    S = set(H)
    m = min(sum(1 for r in H if (r ^ a) in S) for a in range(1, N))
    worst = max(worst, m); cnt += 1
print(f"  n = 3, width 4: all {cnt} multisets of 8 rows: the largest minimum overlap is {worst} (claim: <= 2)")
assert worst <= 2

print("Part D")
for n in (2, 3, 4, 5, 6):
    h = n - 1; w = 2 * n - 2
    rows = [x << h for x in range(1 << h)] + [y for y in range(1 << h)]
    assert len(rows) == 1 << n
    ov = overlaps(rows, w)
    print(f"  n = {n}, width {w}: two axes, minimum overlap {min(ov)} (needs >= 2)")
    assert min(ov) >= 2
