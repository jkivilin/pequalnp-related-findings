#!/usr/bin/env python3
"""Project 239 (post 20352485): the sparse Walsh / sparse exception pair sum, implemented and tested (self-contained).

 W1  The algorithm of the post against brute force, for random lists A, B of masks with signed integer weights:
       split by weight > h = floor(n/2), complement heavy masks (signs absorbed), truncated kernel of degree D = h - r,
       star sums a*(S), |S| <= D, by a restricted superset-sum; for each size i > D separately: send to all D-subsets,
       transform, divide exactly by C(i-j, D-j); corrections for pairs at distance < 2r found by neighbour enumeration.
     n = 8..14, r = 1..3, including adversarial lists (subcubes, Hamming balls, A = B).
 W2  Counters: every pair needing a correction has distance <= 2r - 2; all divisions are exact; D-subsets sent per high
     mask <= C(h, r).
 W3  Dyadic integrality: 2^q divides sum_x a_x (-1)^|x n z| for every z  iff  2^(q-|J|) divides a*(J) for all |J| < q
     (random weight lists, n = 6, 7, all z by brute force); and the heavy-mask formula a*(J) = sum_{T subset J} (-1)^|T| c(T).
 W4  The cost formula sum_{j <= D} C(n, j) + 2^(n-s) sum_{j <= 2r} C(n, j) (log2, per n) for several (n, s) with the
     best r; the smallest s for which the saving factor exceeds n^3."""
import itertools, random
from math import comb, log2
import numpy as np
random.seed(239); np.random.seed(239)
POP = None
def superset_sum(f, n):
    a = f.copy()
    for i in range(n):
        a = a.reshape(-1, 2, 1 << i); a[:, 0, :] += a[:, 1, :]; a = a.reshape(-1)
    return a
def star_sums(lst, n, D, stats):
    """a*(S) = sum_{x superset S} a_x for |S| <= D, all |x| <= h; returns array (entries with |S| > D are zeroed)."""
    N = 1 << n; out = np.zeros(N, dtype=np.int64); low = np.zeros(N, dtype=np.int64); levels = {}
    for x, a in lst:
        i = int(POP[x])
        if i <= D: low[x] += a
        else: levels.setdefault(i, []).append((x, a))
    t = superset_sum(low, n); out += np.where(POP <= D, t, 0)
    for i, items in levels.items():
        g = np.zeros(N, dtype=np.int64)
        for x, a in items:
            bitsx = [k for k in range(n) if (x >> k) & 1]; cnt = 0
            for U in itertools.combinations(bitsx, D): g[sum(1 << k for k in U)] += a; cnt += 1
            stats["max_sent"] = max(stats["max_sent"], cnt)
        t = superset_sum(g, n)
        for j in range(D + 1):
            sel = POP == j; c = comb(i - j, D - j); assert (t[sel] % c == 0).all(); stats["divisions"] += int((t[sel] != 0).sum()); out[sel] += t[sel] // c
    return out
def pair_sum(A, B, n, r):
    h = n // 2; D = h - r; total = 0; stats = {"max_sent": 0, "divisions": 0, "corrections": 0, "max_corr_dist": 0}
    full = (1 << n) - 1
    for ha in (0, 1):
        for hb in (0, 1):
            LA = [(x, a) for x, a in A if (POP[x] > h) == bool(ha)]; LB = [(y, b) for y, b in B if (POP[y] > h) == bool(hb)]
            if not LA or not LB: continue
            # complement heavy masks, absorbing signs:  (-1)^|x n y| = (-1)^|y| (-1)^|xbar n y|, etc.
            if ha and not hb: LA2 = [(x ^ full, a) for x, a in LA]; LB2 = [(y, b * (-1) ** int(POP[y])) for y, b in LB]
            elif hb and not ha: LA2 = [(x, a * (-1) ** int(POP[x])) for x, a in LA]; LB2 = [(y ^ full, b) for y, b in LB]
            elif ha and hb: LA2 = [(x ^ full, a * (-1) ** (n + int(POP[x]))) for x, a in LA]; LB2 = [(y ^ full, b * (-1) ** int(POP[y])) for y, b in LB]
            else: LA2, LB2 = LA, LB
            assert all(POP[x] <= h for x, _ in LA2) and all(POP[y] <= h for y, _ in LB2)
            sa = star_sums(LA2, n, D, stats); sb = star_sums(LB2, n, D, stats)
            sel = POP <= D; total += int((((-2) ** POP[sel].astype(np.int64)) * sa[sel] * sb[sel]).sum())
            # corrections: pairs at distance < 2r
            Bd = {}
            for y, b in LB2: Bd[y] = Bd.get(y, 0) + b
            for x, a in LA2:
                for dist in range(0, 2 * r - 1):
                    for flip in itertools.combinations(range(n), dist):
                        y = x ^ sum(1 << k for k in flip)
                        if y in Bd:
                            k_ = int(POP[x & y])
                            if k_ > D:
                                trunc = sum((-2) ** j * comb(k_, j) for j in range(D + 1)); total += a * Bd[y] * ((-1) ** k_ - trunc); stats["corrections"] += 1; stats["max_corr_dist"] = max(stats["max_corr_dist"], dist)
    return total, stats
def brute(A, B): return sum(a * b * (-1) ** int(POP[x & y]) for x, a in A for y, b in B)
print("W1/W2:")
for n in (8, 10, 12, 13):
    POP = np.array([bin(x).count("1") for x in range(1 << n)]); h = n // 2
    for r in (1, 2, 3):
        if r >= h: continue
        for kind in ("random", "equal lists", "subcube", "ball", "heavy"):
            size = random.randint(40, 160)
            if kind == "random": A = [(random.randrange(1 << n), random.randint(-9, 9)) for _ in range(size)]; B = [(random.randrange(1 << n), random.randint(-9, 9)) for _ in range(size)]
            elif kind == "equal lists": A = [(random.randrange(1 << n), random.randint(-9, 9)) for _ in range(size)]; B = [(x, random.randint(-9, 9)) for x, _ in A]
            elif kind == "subcube":
                free = random.sample(range(n), 6); base = random.randrange(1 << n); pts = [base ^ sum(1 << free[t] for t in range(6) if (m >> t) & 1) for m in range(64)]; A = [(p, random.randint(-9, 9)) for p in pts]; B = [(p, random.randint(-9, 9)) for p in pts]
            elif kind == "ball":
                c = random.randrange(1 << n); pts = [c ^ sum(1 << k for k in fl) for d_ in range(3) for fl in itertools.combinations(range(n), d_)]; A = [(p, random.randint(-9, 9)) for p in pts]; B = [(p, random.randint(-9, 9)) for p in random.sample(pts, len(pts) // 2)]
            else:
                heavy = [x for x in random.sample(range(1 << n), 1 << (n - 2)) if POP[x] > h][:size]; A = [(x, random.randint(-9, 9)) for x in heavy]; B = [(random.choice(heavy), random.randint(-9, 9)) for _ in range(size)]
            got, st = pair_sum(A, B, n, r); want = brute(A, B); assert got == want, (n, r, kind, got, want); assert st["max_corr_dist"] <= max(0, 2 * r - 2) and st["max_sent"] <= comb(h, r)
        print(f"  n = {n}, r = {r} (D = {h - r}): algorithm = brute force on 5 list types (random, A = B, subcube, Hamming ball, all heavy); last run: {st['corrections']} corrections (largest distance {st['max_corr_dist']} <= {2 * r - 2}), {st['divisions']} exact divisions, at most {st['max_sent']} D-subsets per high mask (<= C(h, r) = {comb(h, r)})", flush=True)
print("W3:")
for n in (6, 7):
    POP = np.array([bin(x).count("1") for x in range(1 << n)]); N = 1 << n; agree = 0; trues = 0; heavy_ok = True
    for trial in range(400):
        q = random.randint(1, 4); a = np.zeros(N, dtype=object)
        if trial % 2 == 0:
            for x in random.sample(range(N), random.randint(1, 12)): a[x] = random.randint(-8, 8)
        else:                       # build a list that IS integral: transform of an integer function scaled by 2^q / 2^n when possible
            f = np.array([random.randint(-2, 2) for _ in range(N)], dtype=object); t = f.copy()
            for i in range(n):
                t = t.reshape(-1, 2, 1 << i); t = np.concatenate([t[:, 0, :] + t[:, 1, :], t[:, 0, :] - t[:, 1, :]], axis=1).reshape(-1)
            q = n; a = t                # then 2^(-n) sum_x a_x (-1)^|x n z| = f(z): integral with denominator 2^n
        vals = [sum(int(a[x]) * (-1) ** int(POP[x & z]) for x in range(N) if a[x]) for z in range(N)]; truth = all(v % (1 << q) == 0 for v in vals)
        star = superset_sum(a, n); crit = all(int(star[J]) % (1 << (q - int(POP[J]))) == 0 for J in range(N) if POP[J] < q)
        agree += truth == crit; trues += truth
        # heavy formula: a*(J) = sum_{T subset J} (-1)^|T| c(T), c(T) = sum over x with complement(x) superset T
        comp = np.zeros(N, dtype=object)
        for x in range(N):
            if a[x]: comp[x ^ (N - 1)] += a[x]
        c = superset_sum(comp, n)
        for J in random.sample(range(N), 8): heavy_ok &= int(star[J]) == sum((-1) ** int(POP[T]) * int(c[T]) for T in range(N) if T & J == T)
    print(f"  n = {n}: criterion agrees with brute-force integrality in {agree} of 400 lists ({trues} integral); complement formula for a*(J): {heavy_ok}"); assert agree == 400 and heavy_ok
print("W4:")
for n in (1024, 4096, 16384):
    pre = [0] * (n + 2); c = 1; acc = 0
    for j in range(n + 1):
        acc += c; pre[j] = acc; c = c * (n - j) // (j + 1)
    h = n // 2
    def cost(s, r): return log2(pre[h - r] + (pre[2 * r] << (n - s)))
    line = []
    for s_ in (int(log2(n)) ** 2, int(n ** 0.5 * log2(n) ** 1.5), int(n ** (2 / 3)), n // 20):
        best = min((cost(s_, r), r) for r in range(1, n // 4, max(1, n // 1000))); line.append(f"s = {s_}: saving 2^{n - best[0]:.1f} at r = {best[1]}")
    need = next((s_ for s_ in range(1, n, max(1, n // 2000)) if n - min(cost(s_, r) for r in range(1, n // 4, max(1, n // 300))) > 3 * log2(n)), None)
    print(f"  n = {n} (log2^2 n = {int(log2(n)) ** 2}, sqrt(n) log2^1.5 n = {int(n ** 0.5 * log2(n) ** 1.5)}): " + "; ".join(line) + f"; smallest s with saving > n^3: about {need}", flush=True)
