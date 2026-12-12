#!/usr/bin/env python3
"""Project 202 (post 20348415): toy and numeric checks for supports invariant under within-block permutations.

B1  Gadget degrees (exact ANF, k = 3..12): weights {1, k} (+{0} for even k) has degree <= k - 2; {0^k, 1^k} has degree k - 1.
B2  Lower-bound lemma on arbitrary supports (exact): random polynomials of degree <= R - h on K blocks of k bits.  For
    every inclusion-maximal set B of nonconstant blocks and a witness maximising S: the pair constraints leave >= 2^(h-S)
    points of W; every survivor is nonconstant exactly on B with the same minority counts; the orbit union V has at least
    2^(h-2S) prod C(k, w_i) points in that class.
B3  The construction, executed (K = 5 blocks of k = 3 and 4 bits, t = 2, h = 4; truth table): invariant, degree <= R - h,
    equal to 1 on the ball; and on profiles for larger toys: weight against the sum of the costs and against F.
B4  Numbers: the per-block factor; log2 F - k at C = 3 and nearby; the factor exp(2t/k)(1 + 16t/(k-t+1))^t."""
import itertools, random
from math import comb, log2, lgamma, log, exp, floor, ceil
import numpy as np
random.seed(202); np.random.seed(202)

def anf_degree(tab, nb):
    a = np.array(tab, dtype=np.int64) % 2
    for i in range(nb):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    idx = np.nonzero(a)[0]
    return max((bin(int(x)).count("1") for x in idx), default=-1)
def rand_poly(R, deg):
    n = 1 << R; a = np.zeros(n, dtype=np.int64); pc = np.array([bin(x).count("1") for x in range(n)])
    a[(pc <= deg) & (np.random.rand(n) < 0.5)] = 1
    for i in range(R):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    return a

print("B1")
for k in range(3, 13):
    pc = np.array([bin(x).count("1") for x in range(1 << k)])
    allowed = {1, k} | ({0} if k % 2 == 0 else set()); g = np.isin(pc, list(allowed)).astype(np.int64)
    d1 = anf_degree(g, k); d2 = anf_degree(((pc == 0) | (pc == k)).astype(np.int64), k)
    assert d1 <= k - 2 and d2 == k - 1 and g.sum() <= k + 2
print("  k = 3..12: the singleton gadget has degree <= k - 2 and at most k + 2 points; {0^k, 1^k} has degree exactly k - 1")

print("B2")
def block_stats(x, K, k):
    ws = [bin((x >> (i * k)) & ((1 << k) - 1)).count("1") for i in range(K)]
    return ws
cases = 0; tight = 0
for trial in range(120):
    K, k = random.choice(((3, 3), (2, 4), (4, 2), (3, 4), (2, 5), (2, 6)))
    R = K * k; h = random.randint(1, min(R - 1, 6)); f = rand_poly(R, R - h); W = [int(x) for x in np.nonzero(f)[0]]
    if not W: continue
    info = {}
    for x in W:
        ws = block_stats(x, K, k); N = frozenset(i for i in range(K) if 0 < ws[i] < k); info[x] = (N, ws)
    Ns = {v[0] for v in info.values()}; maximal = [B for B in Ns if not any(B < C for C in Ns)]
    # orbit union V, by profile classes
    profiles = {tuple(v[1]) for v in info.values()}
    for B in maximal:
        if not B: continue
        wit = max((x for x in W if info[x][0] == B), key=lambda x: sum(min(info[x][1][i], k - info[x][1][i]) for i in B))
        wmin = {i: min(info[wit][1][i], k - info[wit][1][i]) for i in B}; S = sum(wmin.values()); pairs = []
        for i in B:
            bits = [(wit >> (i * k + j)) & 1 for j in range(k)]; ones = [j for j in range(k) if bits[j]]; zeros = [j for j in range(k) if not bits[j]]
            pairs += [(i * k + ones[c], i * k + zeros[c]) for c in range(wmin[i])]
        surv = [x for x in W if all(((x >> a) ^ (x >> b)) & 1 for a, b in pairs)]
        assert len(surv) >= 2 ** (h - S) - 1e-9
        for y in surv:
            N, ws = info[y]; assert N == B and all(min(ws[i], k - ws[i]) == wmin[i] for i in B)
        cls = [p for p in profiles if all((0 < p[i] < k) == (i in B) for i in range(K)) and all(min(p[i], k - p[i]) == wmin[i] for i in B)]
        vsize = sum(np.prod([comb(k, pi) for pi in p]) for p in cls); bound = 2.0 ** (h - 2 * S) * np.prod([comb(k, wmin[i]) for i in B])
        assert vsize >= bound - 1e-9; cases += 1; tight += abs(vsize - bound) < 1e-9
print(f"  {cases} (support, maximal B) cases over 120 random polynomials: survivors >= 2^(h-S); all survivors are nonconstant exactly on B with the witness's minority counts; |V in the class| >= 2^(h-2S) prod C(k, w_i) (equality in {tight})")

print("B3")
def profiles_upto(K, t):
    out = []
    def rec(i, left, cur):
        if i == K: out.append(tuple(cur)); return
        for a in range(left + 1): rec(i + 1, left - a, cur + [a])
    rec(0, t, []); return out
def product_set(a, K, k, h):
    """The product indicator of profile a as a set of block-weight vectors (it is a union of whole orbits)."""
    s = sum(1 for x in a if x == 1); m = sum(1 for x in a if x > 0); free = h - 2 * s; assert 0 <= free <= K - m
    opts = []
    for i in range(K):
        if a[i] == 1: opts.append((1, k) + ((0,) if k % 2 == 0 else ()))
        elif a[i] >= 2: opts.append((a[i],))
        else:
            if free > 0: opts.append((0, k)); free -= 1
            else: opts.append((0,))
    return set(itertools.product(*opts))
def construct(K, k, t, h):
    g = set(); used = 0; cost = 0
    for a in sorted(profiles_upto(K, t), key=lambda p: -sum(p)):
        if a not in g:
            P = product_set(a, K, k, h); g ^= P; used += 1; cost += sum(np.prod([comb(k, b) for b in p]) for p in P)
    assert all(a in g for a in profiles_upto(K, t))
    weight = sum(int(np.prod([comb(k, b) for b in p])) for p in g)
    return g, used, cost, weight
for K, k in ((5, 3), (5, 4)):
    t, h = 2, 4; R = K * k; g, used, cost, weight = construct(K, k, t, h)
    x = np.arange(1 << R); prof = np.stack([np.array([bin(v).count("1") for v in range(1 << k)])[(x >> (i * k)) & ((1 << k) - 1)] for i in range(K)], axis=1)
    key = (prof * (k + 1) ** np.arange(K)).sum(axis=1); gk = {sum(b * (k + 1) ** i for i, b in enumerate(p)) for p in g}
    tab = np.isin(key, list(gk)).astype(np.int64); deg = anf_degree(tab, R); pcx = prof.sum(axis=1)
    assert deg <= R - h and tab[pcx <= t].all() and int(tab.sum()) == weight
    print(f"  truth table, K = {K} blocks of k = {k} bits, t = 2, h = 4: {used} products used; degree {deg} <= R - h = {R - h}; equal to 1 on the ball; weight {weight} (sum of product costs {int(cost)})")
for K, k, t, h in ((9, 9, 2, 6), (12, 12, 3, 8), (16, 16, 3, 10), (16, 16, 4, 12)):
    g, used, cost, weight = construct(K, k, t, h); F = 2 ** h * comb(K, t) * (k / 4) ** t
    print(f"  profiles, K = k = {k}, t = {t}, h = {h}: {used} products; weight {weight} = {weight / F:.3f} F (sum of costs {cost / F:.3f} F); every ball profile has value 1")

print("B4")
bad = []
for k in list(range(16, 3000)) + [n * n for n in (64, 128, 256, 1024)]:
    ws = k // 2 - ceil(4 * log2(k))
    if ws < 1: continue
    if min(comb(k, w) / 4.0 ** w if k < 1000 else 2.0 ** (log2(comb(k, w)) - 2 * w) for w in (1, 2, ws - 1, ws) if w >= 1) < k / 4 - 1e-9: bad.append(k)
print(f"  per-block factor C(k, w) 4^-w >= k/4 at w = 1, 2, w* - 1, w* (w* = floor(k/2) - ceil(4 log2 k)) for all k tried with w* >= 1; failures: {bad[:5]}")
def lg2comb(a, b): return (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)
for lg in (4, 6, 10, 20, 40):
    n = 2 ** lg; k = n * n; t = n // lg; row = []
    for C in (2.9, 3.0, 3.1, 3.5):
        h = k - floor(C * n); lF = h + lg2comb(k, t) + t * (log2(k) - 2); row.append(f"C={C}: {(lF - k) / n:+.3f} n")
    corr = exp(2 * t / k) * (1 + 16 * t / (k - t + 1)) ** t
    print(f"  n = 2^{lg}: log2 F - k: " + "; ".join(row) + f";  upper/lower factor <= {corr:.4f} (16 t^2/k = {16 * t * t / k:.4f})")
