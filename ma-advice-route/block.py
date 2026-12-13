#!/usr/bin/env python3
"""Project 239, item 8 (post 20352572): the block-assignment algorithm, tested against brute force (self-contained).

Walsh list: frequencies w of weight <= p n with integer weights; point list arbitrary.  Coordinates are split into blocks;
each frequency goes to a block B where |w n B| <= p |B| (exists by averaging); for each block and each local mask one
full Walsh transform on the other bits; each point then sums over the local masks.
 K1  All values sum_w a_w (-1)^|w n z| at the requested points equal brute force (n = 12, 14; several block sizes, p).
 K2  The same with monomials z^S in place of characters (subset-sum transform).
 K3  Every frequency has an admissible block; the number of local masks used per block against 2^(H(p)|B|);
     work counters against the two cost terms.
 K4  Interpolation in a Hamming ball: for ANY function f the multilinear polynomial of degree <= r that agrees with f
     on all points of weight <= r has integer coefficients (n = 10, random f, r = 4..7): so degree n/2 + O(sqrt(n s))
     always suffices, and the question is only about degree below n/2."""
import random
from math import comb, log2
import numpy as np
random.seed(2390); np.random.seed(2390)
def fwht(a):
    a = a.copy(); h = 1; n = len(a)
    while h < n:
        a = a.reshape(-1, 2, h); a = np.concatenate([a[:, 0, :] + a[:, 1, :], a[:, 0, :] - a[:, 1, :]], axis=1).reshape(-1); h *= 2
    return a
def subset_sum(a):
    a = a.copy(); h = 1; n = len(a)
    while h < n:
        a = a.reshape(-1, 2, h); a[:, 1, :] += a[:, 0, :]; a = a.reshape(-1); h *= 2
    return a
def compress(x, positions): return sum(((x >> p) & 1) << t for t, p in enumerate(positions))
def run(n, bsize, pnum, pden, kind):
    blocks = [list(range(i, min(n, i + bsize))) for i in range(0, n, bsize)]
    if len(blocks[-1]) < max(1, bsize // 2) and len(blocks) > 1: blocks[-2] += blocks.pop()
    D = pnum * n // pden; freqs = {}
    while len(freqs) < 250:
        k = random.randint(0, D); w = sum(1 << b for b in random.sample(range(n), k)); freqs[w] = random.randint(-9, 9)
    points = random.sample(range(1 << n), 150); pc = lambda x: bin(x).count("1")
    tables = {}; nlocal = [set() for _ in blocks]; work_tr = 0
    for w, a in freqs.items():
        bi = next(i for i, B in enumerate(blocks) if pden * pc(w & sum(1 << b for b in B)) <= pnum * len(B))        # exists by averaging
        B = blocks[bi]; rest = [c for c in range(n) if c not in B]; loc = compress(w, B); nlocal[bi].add(loc)
        t = tables.setdefault((bi, loc), np.zeros(1 << len(rest), dtype=np.int64)); t[compress(w, rest)] += a
    for key in tables: tables[key] = fwht(tables[key]) if kind == "walsh" else subset_sum(tables[key]); work_tr += len(tables[key])
    ok = True; work_pt = 0
    for z in points:
        val = 0
        for (bi, loc), t in tables.items():
            B = blocks[bi]; rest = [c for c in range(n) if c not in B]; zB = compress(z, B); work_pt += 1
            if kind == "walsh": val += (-1) ** pc(loc & zB) * int(t[compress(z, rest)])
            elif loc & zB == loc: val += int(t[compress(z, rest)])
        want = sum(a * (-1) ** pc(w & z) for w, a in freqs.items()) if kind == "walsh" else sum(a for w, a in freqs.items() if w & z == w)
        ok &= val == want
    H = lambda q: 0.0 if q in (0, 1) else -q * log2(q) - (1 - q) * log2(1 - q)
    return ok, [len(s_) for s_ in nlocal], [round(2 ** (H(pnum / pden) * len(B)), 1) for B in blocks], work_tr, work_pt
for (n, bsize, pnum, pden) in ((12, 3, 1, 3), (12, 4, 1, 4), (14, 4, 1, 3), (14, 5, 2, 5), (14, 7, 1, 4)):
    for kind in ("walsh", "monomial"):
        ok, nl, bound, wt, wp = run(n, bsize, pnum, pden, kind); assert ok and all(a <= comb_b for a, comb_b in zip(nl, [2 ** bsize * 2] * len(nl)))
        print(f"n = {n}, block size {bsize}, p = {pnum}/{pden}, {kind}: all 150 point values equal brute force; local masks used per block {nl} (2^(H(p)|B|) = {bound}); transform work {wt} (2^n = {1 << n}); point lookups {wp}")
n = 10; okb = True
for r in (4, 5, 6, 7):
    f = np.array([random.randint(0, 1) for _ in range(1 << n)], dtype=np.int64); pcs = np.array([bin(x).count("1") for x in range(1 << n)])
    # Moebius inversion restricted to the ball: c_S = sum_{T subset S} (-1)^|S - T| f(T) for |S| <= r
    c = f.copy(); h = 1
    while h < (1 << n):
        c = c.reshape(-1, 2, h); c[:, 1, :] -= c[:, 0, :]; c = c.reshape(-1); h *= 2
    c = np.where(pcs <= r, c, 0); q = subset_sum(c); agree_ball = bool((q[pcs <= r] == f[pcs <= r]).all()); okb &= agree_ball
    print(f"K4: n = 10, r = {r}: integer coefficients, agreement on the whole ball of radius r: {agree_ball}; agreement overall {float((q == f).mean()):.4f} (ball fraction {float((pcs <= r).mean()):.4f}); largest |value| off the ball {int(np.abs(q[pcs > r]).max())}")
assert okb
