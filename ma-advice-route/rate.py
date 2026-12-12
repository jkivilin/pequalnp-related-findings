#!/usr/bin/env python3
"""Project 167: checks for post 20342453.

R1  The rate: max over b of log2(1 - b + b^(1-delta)) is attained at b = (1-delta)^(1/delta) and
    equals R(delta) = log2(1 + delta (1-delta)^((1-delta)/delta)); R(1/2) = log2(5/4).
    The codebook exponent: max over p of H(delta p) - p H(delta) equals R(delta).
R2  Fiber masses, exactly (rationals): for random maps f from the subsets of [k] to j bits
    and several b, E_P b^(-|S(P)|) <= number of fibers, where S(P) is the intersection of the
    fiber of P and P has independent inclusion probability b.
R3  The tolerant version (mine): with N(P) = {i in P : at most s members of the fiber of P
    omit i}, E_P b^(-|N(P)|) <= (number of fibers) (1 + s k).  Exact, random maps.
R4  The conclusion on small cases: for random families of maps (several seeds) with
    j < R(delta) k output bits, some P and i in P have more than (1 - delta) of the seeds
    with a fiber partner omitting i (and with more than s such partners, tolerant form).
R5  Sharpness numbers: codebook size k C(k,t)/C(m,t), failure (1 - C(m,t)/C(k,t))^N <= e^-k,
    bits against k R(delta') + O(log k)."""
import itertools, math, random
from fractions import Fraction as Fr
random.seed(167)
H = lambda x: 0.0 if x <= 0 or x >= 1 else -(x * math.log2(x) + (1 - x) * math.log2(1 - x))
print("R1")
for d in (0.1, 0.25, 0.5, 0.75, 0.9):
    R = math.log2(1 + d * (1 - d) ** ((1 - d) / d)); bstar = (1 - d) ** (1 / d)
    grid = max((math.log2(1 - b + b ** (1 - d)), b) for b in (i / 20000 for i in range(1, 20000)))
    cb = max(H(d * p) - p * H(d) for p in (i / 20000 for i in range(1, 20000)))
    print(f"  delta = {d}: R = {R:.6f}; grid maximum {grid[0]:.6f} at b = {grid[1]:.4f} (b* = {bstar:.4f}); codebook exponent {cb:.6f}")
    assert abs(grid[0] - R) < 1e-6 and abs(cb - R) < 1e-6
print(f"  R(1/2) = {math.log2(1.25):.6f} = log2(5/4)")

def fibers(k, f):
    fb = {}
    for P in range(1 << k): fb.setdefault(f[P], []).append(P)
    return fb
print("R2 / R3")
cnt = 0
for trial in range(60):
    k = random.choice((4, 5, 6, 7)); j = random.randint(1, k - 1); s = random.choice((0, 1, 3))
    f = [random.randrange(1 << j) for _ in range(1 << k)]; fb = fibers(k, f)
    for b in (Fr(1, 4), Fr(1, 2), Fr(2, 3)):
        tot = Fr(0); tot_s = Fr(0)
        for out, mem in fb.items():
            inter = (1 << k) - 1
            for Q in mem: inter &= Q
            near = 0
            for i in range(k):
                if sum(1 for Q in mem if not (Q >> i) & 1) <= s: near |= 1 << i
            for P in mem:
                w = bin(P).count("1"); pr = b ** w * (1 - b) ** (k - w)
                tot += pr * b ** (-bin(inter).count("1")); tot_s += pr * b ** (-bin(near & P).count("1"))
        assert tot <= len(fb) and tot_s <= len(fb) * (1 + s * k); cnt += 1
print(f"  {cnt} exact cases (k = 4..7, random maps, b = 1/4, 1/2, 2/3, s = 0, 1, 3): both mass bounds hold")
print("R4")
for (k, delta, s) in ((8, 0.5, 0), (10, 0.5, 2), (10, 0.25, 1)):
    R = math.log2(1 + delta * (1 - delta) ** ((1 - delta) / delta)); j = max(1, math.floor(0.9 * R * k)); found_all = True
    for trial in range(20):
        nseeds = 7; fams = [[random.randrange(1 << j) for _ in range(1 << k)] for _ in range(nseeds)]
        fbs = [fibers(k, f) for f in fams]; best = 0
        for P in random.sample(range(1, 1 << k), 60):
            for i in range(k):
                if not (P >> i) & 1: continue
                good = sum(1 for v in range(nseeds) if sum(1 for Q in fbs[v][fams[v][P]] if not (Q >> i) & 1) > s)
                best = max(best, good)
        found_all &= best > (1 - delta) * nseeds
    print(f"  k = {k}, delta = {delta}, {j} output bits (R k = {R * k:.2f}), s = {s}: in 20 random families of 7 seeds some (P, i) has more than (1 - delta) of the seeds with more than s partners omitting i: {found_all}")
print("R5")
for (k, dp) in ((200, 0.55), (2000, 0.55), (2000, 0.3)):
    R = math.log2(1 + dp * (1 - dp) ** ((1 - dp) / dp)); worst = 0.0
    for m in range(1, k + 1):
        t = math.ceil(dp * m); lgN = math.log2(k) + (math.lgamma(k + 1) - math.lgamma(t + 1) - math.lgamma(k - t + 1) - math.lgamma(m + 1) + math.lgamma(t + 1) + math.lgamma(m - t + 1)) / math.log(2)
        worst = max(worst, lgN + math.log2(k + 1))
    print(f"  k = {k}, delta' = {dp}: largest label length over the weights m: {worst:.1f} bits; k R(delta') = {k * R:.1f}; excess {worst - k * R:.1f} (log2 k = {math.log2(k):.1f}); failure per set <= e^-k")
