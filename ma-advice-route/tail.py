#!/usr/bin/env python3
"""Project 219 (post 20350660): exact checks of the median conversion and of the field-independent tail bound.

A1  Pathwidth -> cutwidth for cubic graphs: random cubic (multi-free) graphs, path decompositions from random and from
    BFS-like vertex orders, every edge scheduled at a distinct time in a bag holding both ends; order the vertices by the
    median of their three edge times; cutwidth of that order <= width + 2.
B1  For random polynomials of degree <= d on R bits over GF(2), GF(3), GF(5) and the rationals (integer coefficients),
    W = nonzero set: mean weight >= (R - d)/2; A_j = sum_x C(R - |x|, j) <= |W| 2^-j C(R+d, j); 2(j+1) A_(j+1) <= (R+d-j) A_j;
    sum_W p^|x| <= |W| p^-d ((1+p)/2)^(R+d) for a grid of rational p (exact fractions).
B2  The numbers of the application, including the integer inequality."""
import itertools, random
from fractions import Fraction as Fr
from math import comb, log2
random.seed(219)

print("A1")
def random_cubic(n):
    while True:
        pts = [v for v in range(n) for _ in range(3)]; random.shuffle(pts); edges = set(); ok = True
        for i in range(0, len(pts), 2):
            a, b = pts[i], pts[i + 1]
            if a == b or (min(a, b), max(a, b)) in edges: ok = False; break
            edges.add((min(a, b), max(a, b)))
        if ok: return sorted(edges)
cnt = 0; worst = -99; hist = {}
for trial in range(400):
    n = random.choice((8, 12, 16, 24, 40)); E = random_cubic(n); adj = {v: [] for v in range(n)}
    for a, b in E: adj[a].append(b); adj[b].append(a)
    if trial % 2: order = random.sample(range(n), n)
    else:
        order = []; seen = set(); queue = [random.randrange(n)]
        while len(order) < n:
            if not queue: queue = [next(v for v in range(n) if v not in seen)]
            v = queue.pop(0)
            if v in seen: continue
            seen.add(v); order.append(v); queue += [w for w in adj[v] if w not in seen]
    pos = {v: i for i, v in enumerate(order)}
    # bags: B_i = {order[i]} + earlier vertices with a later neighbour (vertex separation decomposition)
    last = {v: max([pos[w] for w in adj[v]] + [pos[v]]) for v in range(n)}
    bags = [set(v for v in order[:i + 1] if last[v] >= i) for i in range(n)]; width = max(len(b) for b in bags) - 1
    for a, b in E: assert any(a in bg and b in bg for bg in bags)
    # schedule each edge at a bag containing both ends (random admissible bag), then make times distinct
    sched = []
    for a, b in E:
        ok_bags = [i for i, bg in enumerate(bags) if a in bg and b in bg]; sched.append((random.choice(ok_bags), random.random(), (a, b)))
    sched.sort(); time = {e: t for t, (_, _, e) in enumerate(sched)}
    med = {v: sorted(time[(min(v, w), max(v, w))] for w in adj[v])[1] for v in range(n)}
    vorder = sorted(range(n), key=lambda v: (med[v], random.random())); vp = {v: i for i, v in enumerate(vorder)}
    cw = max(sum(1 for a, b in E if min(vp[a], vp[b]) <= i < max(vp[a], vp[b])) for i in range(n - 1))
    assert cw <= width + 2; worst = max(worst, cw - width); hist[cw - width] = hist.get(cw - width, 0) + 1; cnt += 1
print(f"  {cnt} random cubic graphs (8..40 vertices), random admissible schedules: cutwidth of the median order <= width + 2 in all; distribution of cutwidth - width: {dict(sorted(hist.items()))}")
for delta in (0.5, 0.1, 0.01):
    eps = delta / 36; print(f"  delta = {delta}: (1/6 + delta/36)(6 - 2 delta) = {(1 / 6 + eps) * (6 - 2 * delta):.6f} < 1 (margin {1 - (1 / 6 + eps) * (6 - 2 * delta):.6f} n)")

print("B1")
def rand_poly_values(R, d, field):
    monos = [m for m in range(1 << R) if bin(m).count("1") <= d]; coef = {}
    for m in monos:
        if random.random() < 0.6: coef[m] = random.randint(-3, 3) if field == 0 else random.randrange(field)
    if not any(coef.values()): coef[random.choice(monos)] = 1
    vals = []
    for x in range(1 << R):
        s = sum(c for m, c in coef.items() if m & x == m); vals.append(s if field == 0 else s % field)
    return vals
cnt = 0; tight = 0
grid = [Fr(1, 10), Fr(1, 3), Fr(1, 2), Fr(7, 10), Fr(2231, 2489), Fr(1)]
for trial in range(600):
    R = random.randint(3, 9); d = random.randint(0, R); field = random.choice((2, 3, 5, 0)); vals = rand_poly_values(R, d, field)
    W = [x for x in range(1 << R) if vals[x] != 0]
    if not W: continue
    wts = [bin(x).count("1") for x in W]; N = len(W)
    assert 2 * sum(wts) >= N * (R - d) and N >= 2 ** (R - d)
    A = [sum(comb(R - w, j) for w in wts) for j in range(R + 1)]
    assert all(Fr(A[j]) <= Fr(N * comb(R + d, j), 2 ** j) for j in range(R + 1)) and all(2 * (j + 1) * A[j + 1] <= (R + d - j) * A[j] for j in range(R))
    for p in grid:
        lhs = sum(p ** w for w in wts); rhs = N * p ** (-d) * ((1 + p) / 2) ** (R + d); assert lhs <= rhs; tight += lhs == rhs
    cnt += 1
print(f"  {cnt} random polynomials (R = 3..9, all degrees, fields GF(2), GF(3), GF(5), Q): mean weight >= (R - d)/2; |W| >= 2^(R-d); the A_j bounds and the recursion; the tail bound at six rational p (exact; equality in {tight} (case, p) pairs)")

print("B2")
lhs = (2360 ** 4720) ** 20 * 2 ** 203; rhs = (2231 ** 2231 * 2489 ** 2489) ** 20
print(f"  (2360^4720)^20 * 2^203 < (2231^2231 * 2489^2489)^20: {lhs < rhs}  (log2 ratio {log2(rhs) - log2(lhs) if False else (rhs.bit_length() - lhs.bit_length())} bits, coarse)")
p = 2231 / 2489; expo = 2.01 - 2.231 * log2(p) + 4.72 * log2((1 + p) / 2)
def H(x): return -x * log2(x) - (1 - x) * log2(1 - x)
print(f"  p = 2231/2489 = {p:.6f}; (1+p)/2 = 2360/2489; exponent 2.01 - 2.231 log2 p + 4.72 log2((1+p)/2) = {expo:.5f} (<= 1.99985); layer 3.01 H(.521/3.01) = {3.01 * H(0.521 / 3.01):.5f}; 2b = {2 * 0.99996:.5f}; bad fraction 2^({1 + 0}+{expo - 2 * 0.99996:.5f} n)")
best = min(((2.01 - (t + 1.71) * log2(q / 1000) + 4.72 * log2((1 + q / 1000) / 2)) - 0, q) for q in range(500, 1000) for t in (0.521,))
print(f"  best p for t = .521: p = {best[1] / 1000}: exponent {best[0]:.5f}; the degree could be raised only slightly: d = 1.72 gives {min(2.01 - (0.521 + 1.72) * log2(q / 1000) + (3.01 + 1.72) * log2((1 + q / 1000) / 2) for q in range(500, 1000)):.5f} at the same t")
