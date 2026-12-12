#!/usr/bin/env python3
"""Project 207 (post 20349085): toy run of the construction and the numbers.

F1  The constant: sup over q in (0,1] of ln((1+q) 2^(-1.5 q))/q, and the potential sum for the real parameters.
F2  Toy T by the method of conditional expectations: F_2^4, d = 2, M = 32 * 2^d * (d(t+1)+1); exhaustive check that every
    affine flat of codimension j <= 2 holds at most (3/2) 2^-j of T.
F3  Toy S in F_2^8 = F_16^2: points (u, a u), u in T, a in a set of L field elements.  Exhaustive over all 43,180 affine
    flats of codimension 2: the largest fraction of S in a flat, against (3/2)(2^-d + (g-1)/L); and the fraction for the
    flat {Tr(lambda_i (a - a0) u) = 0}, which contains a whole fibre.
F4  Sizes: L M against r k^2 log2 k, the lower bound 2.25 k^2 (g-1)(t-d+1) for this product form, and 1.5 k (r-d+1)
    for any translate test."""
import itertools, random
from math import log, log2, ceil, exp
random.seed(207)

print("F1")
worst = max(log((1 + q) * 2 ** (-1.5 * q)) / q for q in [i / 10000 for i in range(1, 10001)])
print(f"  sup_q ln((1+q) 2^(-1.5q))/q = {worst:.5f} (limit 1 - 1.5 ln 2 = {1 - 1.5 * log(2):.5f} as q -> 0; at q = 1: {log(2 * 2 ** -1.5):.4f}), so (1+q)^M 2^(-3qM/2) <= exp(-.039 q M) for all q in (0,1]")
for n in (2 ** 6, 2 ** 10, 2 ** 20):
    r = n ** 3; k = n; d = ceil(log2(4 * k)); t = ceil(log2(16 * r * k)); M = 32 * 2 ** d * (d * (t + 1) + 1)
    lnsum = d * (t + 1) * log(2) - 0.039 * 2 ** -d * M
    print(f"  n = {n}: d = {d}, t = {t}; ln(sum of expectations) <= d(t+1) ln 2 - .039 * 2^-d * M = {lnsum:.1f} < 0; d(t+1) = {d * (t + 1)} = {d * (t + 1) / log2(n) ** 2:.1f} log2^2 n")

print("F2")
t = 4; d = 2; M = 32 * 2 ** d * (d * (t + 1) + 1)
def forms_rank(fs):
    basis = []
    for v in fs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)
def par(x): return bin(x).count("1") & 1
def flats(nbits, maxcod):
    out = [(0, frozenset(range(1 << nbits)))]
    seen = set()
    for j in range(1, maxcod + 1):
        for fs in itertools.combinations(range(1, 1 << nbits), j):
            if forms_rank(list(fs)) < j: continue
            span = frozenset(x for x in range(1 << nbits) if all(par(x & f) == 0 for f in fs))
            if span in seen: continue
            seen.add(span)
            for rhs in itertools.product((0, 1), repeat=j):
                out.append((j, frozenset(x for x in range(1 << nbits) if all(par(x & f) == b for f, b in zip(fs, rhs)))))
    return out
FL = flats(t, d); print(f"  F_2^{t}: {len(FL)} affine flats of codimension <= {d}; M = {M}")
member = [[u in S_ for (j, S_) in FL] for u in range(1 << t)]; qs = [2.0 ** -j for j, _ in FL]
logw = [-1.5 * q * M * log(2) for q in qs]                       # log of 2^(X - 3qM/2) so far
T = []
for i in range(M):
    rem = M - i - 1; best = None
    for u in range(1 << t):
        val = sum(exp(lw + (log(2) if member[u][f] else 0.0) + rem * log(1 + qs[f])) for f, lw in enumerate(logw))
        if best is None or val < best[0]: best = (val, u)
    u = best[1]; T.append(u)
    for f in range(len(FL)):
        if member[u][f]: logw[f] += log(2)
mx = max(sum(1 for u in T if u in S_) / M / 2.0 ** -j for j, S_ in FL)
assert mx <= 1.5 + 1e-9 and best[0] < 1
print(f"  greedy T: final potential sum {best[0]:.3e} < 1; the largest (fraction of T in a flat)/2^-j is {mx:.4f} <= 1.5")

print("F3")
def mul16(a, b):
    r_ = 0
    for i in range(4):
        if (b >> i) & 1: r_ ^= a << i
    for i in range(7, 3, -1):
        if (r_ >> i) & 1: r_ ^= 0b10011 << (i - 4)
    return r_
g = 2
for Lcount in (8, 15):
    As = list(range(1, 1 + Lcount)); weight = {}
    for a in As:
        for u in T:
            p = u | (mul16(a, u) << 4); weight[p] = weight.get(p, 0) + 1
    tot = Lcount * M; wv = [weight.get(x, 0) for x in range(256)]
    best = 0.0; seen = set()
    for f1 in range(1, 256):
        for f2 in range(f1 + 1, 256):
            key = frozenset((f1, f2, f1 ^ f2))
            if key in seen: continue
            seen.add(key); cnt = [0, 0, 0, 0]
            for x in range(256):
                if wv[x]: cnt[par(x & f1) | (par(x & f2) << 1)] += wv[x]
            best = max(best, max(cnt) / tot)
    bound = 1.5 * (2.0 ** -d + (g - 1) / Lcount)
    # the fibre flat: forms u -> Tr(lam (a - a0) u) for two independent lam; contains every (u, a0 u)
    a0 = As[0]; fibre = sum(1 for u in T) / tot                    # the whole fibre a = a0 lies in it
    print(f"  L = {Lcount}: {len(seen) * 4} flats of codimension 2 in F_2^8; the largest fraction of S in one flat is {best:.4f} <= (3/2)(2^-d + (g-1)/L) = {bound:.4f}; a flat through a whole fibre holds at least 1/L = {fibre:.4f}")
    assert best <= bound + 1e-9

print("F4")
for n in (2 ** 6, 2 ** 10, 2 ** 20):
    r = n ** 3; k = n; d = ceil(log2(4 * k)); t = ceil(log2(16 * r * k)); g = ceil(r / t); L = 16 * k * g; M = 32 * 2 ** d * (d * (t + 1) + 1)
    lb_prod = 2.25 * k * k * (g - 1) * (t - d + 1); lb_any = 1.5 * k * (r - d + 1)
    print(f"  n = {n}: L M = {L * M:.3e} = {L * M / (r * k * k * log2(k)):.0f} r k^2 log2 k; product-form lower bound 2.25 k^2 (g-1)(t-d+1) = {lb_prod / (r * k * k):.2f} r k^2; any translate test needs > 1.5 k (r-d+1) = {lb_any / (r * k):.2f} r k; random S: about {8 * k * d * r / (r * k * log2(k)):.0f} r k log2 k")
