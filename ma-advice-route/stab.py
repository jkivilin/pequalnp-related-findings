#!/usr/bin/env python3
"""Project 236 (post 20352317): eta <= 5 delta(W); exact tests (self-contained).

W subset of GF(2)^n, m = |W|, L = total degree of a degree-ordered basis of polynomial functions on W over GF(2),
D = m log2 m - 2 L, B = number of ordered triples (x, y, z) in W^3 with x + y + z not in W, eta = B / m^3, delta = D / m.
g(x) = 1/(5 (x-3)^2) for x >= 6 and (15 - 2x)/135 for 3 <= x <= 6.
 S1  g: continuity and slope at 6, convexity on a grid, (1/4) g((m+3)/2) = g(m) for m >= 9, m^2 g(m) >= 1/5 for m >= 3.
 S2  ALL 65535 nonempty subsets of GF(2)^4: D >= B g(m) (m >= 3), eta <= 5 delta, the largest eta/delta and where.
 S3  The averaging step: for every subset of GF(2)^4 with m >= 9, the average over all 16 linear bits of
     B_0 g(m_0) + B_1 g(m_1) is >= B g(m); bad triples of a part are exactly the surviving bad triples of W.
 S4  Small cases: every affine type of a set with 3 <= m <= 8 (any ambient dimension; affine dimension d <= 7): for
     non-flats L = 2m - 2 - d, and D >= B g(m); the values B = 36, 48, 42 for 5, 6, 7 points spanning a 3-cube; 42/18/6.
 S5  GF(2)^5 and GF(2)^6: random sets, near-flats and hill-climbing for the largest eta/delta."""
import itertools, random
from math import log2
import numpy as np
random.seed(236); np.random.seed(236)
def g(x): return 1 / (5 * (x - 3) ** 2) if x >= 6 else (15 - 2 * x) / 135
ok = abs(g(6) - 1 / 45) < 1e-15 and abs((g(6 + 1e-6) - g(6)) / 1e-6 + 2 / 135) < 1e-5 and all(g(x - 0.01) + g(x + 0.01) >= 2 * g(x) - 1e-15 for x in np.arange(3.02, 40, 0.01))
ok &= all(abs(g((m + 3) / 2) / 4 - g(m)) < 1e-15 for m in range(9, 500)) and all(m * m * g(m) >= 1 / 5 - 1e-12 for m in range(3, 500))
print(f"S1: g is C^1 at 6, convex, (1/4) g((m+3)/2) = g(m) for 9 <= m < 500, m^2 g(m) >= 1/5 for 3 <= m < 500: {ok}; (1/4) g((m+3)/2) / g(m) at m = 8, 7, 6: {g(5.5) / 4 / g(8):.3f}, {g(5) / 4 / g(7):.3f}, {g(4.5) / 4 / g(6):.3f} (below 1: the step needs m >= 9)"); assert ok
def L_of(W, n):
    W = list(W); m = len(W); basis = []; L = 0; rk = 0
    for dg in range(n + 1):
        for S in MASKS[n][dg]:
            v = 0
            for idx, x in enumerate(W):
                if x & S == S: v |= 1 << idx
            for b in basis: v = min(v, v ^ b)
            if v: basis.append(v); basis.sort(reverse=True); L += dg; rk += 1
            if rk == m: return L
    return L
MASKS = {n: [[s for s in range(1 << n) if bin(s).count("1") == dg] for dg in range(n + 1)] for n in range(1, 8)}
def B_of(W):
    Ws = set(W); return sum(1 for x in W for y in W for z in W if (x ^ y ^ z) not in Ws)
def aff_dim(W):
    W = list(W); base = W[0]; rows = [x ^ base for x in W[1:]]; r = 0
    while rows:
        p = rows.pop()
        if p == 0: continue
        r += 1; hb = p.bit_length() - 1; rows = [x ^ p if (x >> hb) & 1 else x for x in rows]
    return r
# ---------- S2 : all subsets of GF(2)^4, B by Walsh-Hadamard
n = 4; N = 16; ind = ((np.arange(1 << N)[:, None] >> np.arange(N)[None, :]) & 1).astype(np.float64); Hd = np.array([[(-1) ** bin(a & b).count("1") for b in range(N)] for a in range(N)], dtype=np.float64)
r3 = np.rint(((ind @ Hd) ** 3) @ Hd / N).astype(np.int64); Ball = (r3 * (1 - ind.astype(np.int64))).sum(axis=1); msz = ind.sum(axis=1).astype(np.int64)
viol = 0; viol5 = 0; best = (0.0, None); Dall = np.zeros(1 << N); checked = 0
for w in range(1, 1 << N):
    W = [x for x in range(N) if (w >> x) & 1]; m = len(W); D = m * log2(m) - 2 * L_of(W, n); Dall[w] = D; B = int(Ball[w]); assert D >= -1e-9
    if m >= 3:
        checked += 1; viol += D < B * g(m) - 1e-9; viol5 += B / m ** 3 > 5 * D / m + 1e-9
        if D > 1e-9 and B / m ** 2 / D > best[0]: best = (B / m ** 2 / D, W)
        if D <= 1e-9: assert B == 0
print(f"S2: all {checked} subsets of GF(2)^4 with m >= 3: D >= B g(m) violated {viol} times; eta <= 5 delta violated {viol5} times; largest eta/delta = {best[0]:.4f} at m = {len(best[1])}, W = {best[1]}"); assert viol == 0 and viol5 == 0
assert all(B_of([x for x in range(N) if (w >> x) & 1]) == int(Ball[w]) for w in random.sample(range(1, 1 << N), 300))
# ---------- S3
cnt3 = 0; viol3 = 0; minratio = 9.9
for w in range(1, 1 << N):
    m = int(msz[w])
    if m < 9 or Ball[w] == 0: continue
    tot = 0.0
    for lam in range(N):
        w0 = sum(1 << x for x in range(N) if (w >> x) & 1 and bin(x & lam).count("1") % 2 == 0); w1 = w ^ w0
        for part in (w0, w1):
            if part and msz[part] >= 3: tot += Ball[part] * g(int(msz[part]))
    avg = tot / N; cnt3 += 1; viol3 += avg < Ball[w] * g(m) - 1e-9; minratio = min(minratio, avg / (Ball[w] * g(m)))
surv_ok = True
for _ in range(300):
    w = random.randrange(1, 1 << N); lam = random.randrange(1, N); Wl = [x for x in range(N) if (w >> x) & 1]; Ws = set(Wl)
    for side in (0, 1):
        P = [x for x in Wl if bin(x & lam).count("1") % 2 == side]; Ps = set(P)
        surv_ok &= sum(1 for x in P for y in P for z in P if (x ^ y ^ z) not in Ws) == sum(1 for x in P for y in P for z in P if (x ^ y ^ z) not in Ps)
print(f"S3: {cnt3} subsets of GF(2)^4 with m >= 9 and B > 0: average over the 16 linear bits >= B g(m): violations {viol3}; smallest average / (B g(m)) = {minratio:.4f}; bad triples of a part = surviving bad triples: {surv_ok}"); assert viol3 == 0 and surv_ok
# ---------- S4
cases = 0; table = {}
for d in range(2, 8):
    basepts = [0] + [1 << i for i in range(d)]; others = [x for x in range(1 << d) if x not in basepts]
    for extra in range(0, 8 - (d + 1) + 1):
        for add in itertools.combinations(others, extra):
            W = basepts + list(add); m = len(W)
            if m < 3: continue
            L = L_of(W, d); D = m * log2(m) - 2 * L; B = B_of(W); flat = m == 1 << d; cases += 1
            if not flat: assert L == 2 * m - 2 - d, (W, L)
            assert D >= B * g(m) - 1e-9 and B <= m * (m - 1) * (m - 2)
            key = (m, d); t = table.setdefault(key, [0, 0, 9.9, set()]); t[0] += 1; t[1] = max(t[1], B); t[3].add(B)
            if B: t[2] = min(t[2], D / (B * g(m)))
print(f"S4: {cases} sets covering every affine type with 3 <= m <= 8: L = 2m - 2 - d for non-flats and D >= B g(m) in all")
print("    (m, d): largest B, smallest D / (B g(m)): " + "; ".join(f"({m},{d}): {t[1]}, {t[2]:.3f}" for (m, d), t in sorted(table.items()) if t[1] > 0))
print(f"    three-cube: B values for m = 5, 6, 7 with d = 3: {sorted(table[(5, 3)][3])}, {sorted(table[(6, 3)][3])}, {sorted(table[(7, 3)][3])}")
q = 7; trip = [(x, y, x ^ y ^ q) for x in range(8) for y in range(8) if len({x, y, x ^ y ^ q}) == 3]; pp = 0; p2 = 1
print(f"    ordered triples of distinct points of the 3-cube summing to a fixed q: {len(trip)}; using another fixed point: {sum(1 for t in trip if pp in t)}; using two other fixed points: {sum(1 for t in trip if pp in t and p2 in t)}")
assert sorted(table[(5, 3)][3]) == [36] and sorted(table[(6, 3)][3]) == [48] and sorted(table[(7, 3)][3]) == [42] and len(trip) == 42
# ---------- S5
best5 = (0.0, None); n5 = 0
def ratio(W, n):
    m = len(W)
    if m < 3: return 0.0
    D = m * log2(m) - 2 * L_of(W, n)
    if D < 1e-9: return 0.0
    B = B_of(W); assert D >= B * g(m) - 1e-9; return B / m ** 2 / D
for n in (5, 6):
    for trial in range(250):
        kind = random.choice(("random", "nearflat", "small"))
        if kind == "random": W = random.sample(range(1 << n), random.randint(3, 1 << (n - 1)))
        elif kind == "small": W = random.sample(range(1 << n), random.randint(3, 9))
        else:
            dim = random.randint(2, n - 1); span = {0}
            while len(span) < 1 << dim:
                gg = random.randrange(1, 1 << n)
                if gg not in span: span |= {s ^ gg for s in span}
            W = set(span)
            for _ in range(random.randint(1, 3)): W ^= {random.randrange(1 << n)}
            W = sorted(W)
        r = ratio(W, n); n5 += 1
        if r > best5[0]: best5 = (r, (n, sorted(W)))
    for run in range(12):
        W = set(random.sample(range(1 << n), random.randint(4, 12))); cur = ratio(sorted(W), n)
        for step in range(120):
            W2 = W ^ {random.randrange(1 << n)}
            if len(W2) < 3: continue
            r2 = ratio(sorted(W2), n)
            if r2 >= cur: W, cur = W2, r2
        n5 += 1
        if cur > best5[0]: best5 = (cur, (n, sorted(W)))
print(f"S5: GF(2)^5 and GF(2)^6: {n5} random sets, near-flats and hill-climbing runs: D >= B g(m) always; largest eta/delta = {best5[0]:.4f} at n = {best5[1][0]}, m = {len(best5[1][1])}, W = {best5[1][1]}")
