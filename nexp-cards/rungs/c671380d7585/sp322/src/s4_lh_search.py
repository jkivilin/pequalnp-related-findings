#!/usr/bin/env python3
"""S4 numerics: light-hyperplane (LH) quantity for low-weight Reed-Muller words.

For f in RM(r, m) with M = 2^(m-r), w = wt(f), S = supp f:
  imb(f)   = max |sum_{x in S} (-1)^{l.x}| over linear l != 0 that are not constant on S
  delta(f) = imb(f) / M   (the lighter side of the best hyperplane has ratio (w - imb)/M = ratio - delta)
LH conjecture (large degree): primitive f (affine hull of S = F_2^m) with 2 < ratio <= 4 has delta >= const.

Part A: exact values for explicit families (q1*q2, sums of monomials, ...).
Part B: random walk on RM(r,m) words of weight <= 4M (moves f += indicator of a codim-r flat,
        flats spanned by points of S or random points), recording min delta over primitive words
        with ratio in (2, 4].  This is a heuristic search, not an enumeration.
Usage: python3 -I s4_lh_search.py PART [args]
"""
import sys
import numpy as np


def popcount_arr(m):
    x = np.arange(1 << m)
    c = np.zeros(1 << m, dtype=np.int64)
    for i in range(m):
        c += (x >> i) & 1
    return c


def anf_degree(f, m, pc):
    a = f.copy().astype(np.uint8)
    for i in range(m):
        s = 1 << i
        a = a.reshape(-1, 2 * s)
        a[:, s:] ^= a[:, :s]
        a = a.reshape(-1)
    idx = np.nonzero(a)[0]
    return int(pc[idx].max()) if idx.size else -1


def wht(f):
    v = f.astype(np.int64).copy()
    n = v.size
    h = 1
    while h < n:
        v = v.reshape(-1, 2 * h)
        a = v[:, :h].copy()
        b = v[:, h:].copy()
        v[:, :h] = a + b
        v[:, h:] = a - b
        v = v.reshape(-1)
        h *= 2
    return v


def hull_dim(f, m):
    pts = np.nonzero(f)[0]
    x0 = pts[0]
    bas = [0] * m
    nb = 0
    for x in pts:
        v = int(x ^ x0)
        for bit in range(m - 1, -1, -1):
            if not v:
                break
            if v >> bit & 1:
                if not bas[bit]:
                    bas[bit] = v
                    nb += 1
                    v = 0
                    break
                v ^= bas[bit]
    return nb


def lh_delta(f, m, r):
    w = int(f.sum())
    M = 1 << (m - r)
    W = np.abs(wht(f))
    W[0] = 0
    W[W >= w] = 0
    return int(W.max()) / M


def monomial(m, varset):
    x = np.arange(1 << m)
    mk = np.ones(1 << m, dtype=np.uint8)
    for v in varset:
        mk &= ((x >> v) & 1).astype(np.uint8)
    return mk


def bent(m, vars_):
    x = np.arange(1 << m)
    q = np.zeros(1 << m, dtype=np.uint8)
    for i in range(0, len(vars_), 2):
        q ^= (((x >> vars_[i]) & 1) & ((x >> vars_[i + 1]) & 1)).astype(np.uint8)
    return q


def report(name, f, m, r, pc):
    w = int(f.sum())
    M = 1 << (m - r)
    d = anf_degree(f, m, pc)
    hd = hull_dim(f, m)
    print(f"{name:34s} m={m:2d} r={r} deg={d} w={w:6d} ratio={w / M:6.3f} hull_codim={m - hd} "
          f"delta={lh_delta(f, m, r):.4f}", flush=True)


def part_a():
    for mu in (1, 2, 3):
        m = 4 * mu
        pc = popcount_arr(m)
        q1 = bent(m, list(range(0, 2 * mu)))
        q2 = bent(m, list(range(2 * mu, 4 * mu)))
        report(f"q1*q2 (bent, 2mu={2 * mu} each)", q1 & q2, m, 4, pc)
    for a in (2, 3):
        m = 2 * a + 4
        pc = popcount_arr(m)
        X = monomial(m, range(0, a))
        Y = monomial(m, range(a, 2 * a))
        q = bent(m, list(range(2 * a, 2 * a + 4)))
        report(f"(X+Y)*q, deg X={a}", (X ^ Y) & q, m, a + 2, pc)
    for a in (2, 3):
        m = 4 * a
        pc = popcount_arr(m)
        f = np.zeros(1 << m, dtype=np.uint8)
        for i in range(4):
            f ^= monomial(m, range(i * a, (i + 1) * a))
        report(f"X+Y+Z+W, deg {a}", f, m, a, pc)
    for a in (2, 3):
        m = 2 * a + 8
        if m > 14:
            continue
        pc = popcount_arr(m)
        X = monomial(m, range(0, a))
        Y = monomial(m, range(a, 2 * a))
        q1 = bent(m, list(range(2 * a, 2 * a + 4)))
        q2 = bent(m, list(range(2 * a + 4, 2 * a + 8)))
        report(f"X*q1+Y*q2, deg X={a}", (X & q1) ^ (Y & q2), m, a + 2, pc)


def affine_span_flat(points, m):
    p0 = int(points[0])
    bas = []
    for p in points[1:]:
        v = int(p) ^ p0
        for b in bas:
            v = min(v, v ^ b)
        if v:
            bas.append(v)
            bas.sort(reverse=True)
    span = [0]
    for b in bas:
        span = span + [u ^ b for u in span]
    return p0 ^ np.array(span, dtype=np.int64), len(bas)


def part_b(m, r, steps, seed, temp):
    rng = np.random.default_rng(seed)
    pc = popcount_arr(m)
    s = m - r
    M = 1 << s
    N = 1 << m
    best = {}  # ratio bucket -> (delta, word hex)
    # start from 4 random codim-r flats summed, retry until weight <= 4M
    f = np.zeros(N, dtype=np.uint8)
    nprim = 0
    acc = 0
    for it in range(steps):
        S = np.nonzero(f)[0]
        # choose s+1 points: mostly from S
        pts = []
        while True:
            k = s + 1
            pts = []
            for _ in range(k):
                if S.size and rng.random() < 0.75:
                    pts.append(int(S[rng.integers(S.size)]))
                else:
                    pts.append(int(rng.integers(N)))
            F, dim = affine_span_flat(pts, m)
            if dim == s:
                break
            if dim < s:
                # pad with random directions
                extra = [int(rng.integers(N)) for _ in range(s - dim)]
                F, dim = affine_span_flat(list(pts) + extra, m)
                if dim == s:
                    break
        g = f.copy()
        g[F] ^= 1
        wg = int(g.sum())
        wf = int(f.sum())
        if wg == 0 or wg > 4 * M:
            continue
        if wg > wf and rng.random() > np.exp(-(wg - wf) / (temp * M)):
            continue
        f = g
        acc += 1
        ratio = wg / M
        if ratio <= 2:
            continue
        if hull_dim(f, m) < m:
            continue
        nprim += 1
        d = lh_delta(f, m, r)
        key = round(ratio * 4) / 4
        if key not in best or d < best[key][0]:
            deg = anf_degree(f, m, pc)
            best[key] = (d, deg, ''.join('1' if b else '0' for b in f))
    print(f"m={m} r={r} steps={steps} accepted={acc} primitive_ratio>2_visits={nprim} seed={seed} temp={temp}")
    for key in sorted(best):
        d, deg, word = best[key]
        print(f"  ratio~{key:5.2f}  min delta={d:.4f}  deg={deg}  word={int(word[::-1], 2):x}")


if __name__ == "__main__":
    if sys.argv[1] == "A":
        part_a()
    else:
        m, r, steps, seed, temp = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
        part_b(m, r, steps, seed, temp)
