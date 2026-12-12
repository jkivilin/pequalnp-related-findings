#!/usr/bin/env python3
"""Exact checks for project 130 (affine mixtures on low-degree zero sets).

V = common zero set of t random polynomials of degree <= d in F_2^N (with a planted zero).
For a direction space U, the good cosets are the cosets of U inside V.
M1.  Whenever N - i > t * sum_{j<d} (d-j) C(i,j) and U has dimension i with a good coset, the
     number of good U-cosets is even.  Checked along the whole mixture tree (M2).
M2.  The mixture: from U, an unordered pair of good cosets, uniform, then a uniform point.
     Exact distribution over the next direction W and exact check that the resulting law is
     (a) uniform on V_U and (b) uniform on V_W given W.  Iterated to depth k; at the end the
     law of the point is compared with uniform on V, exactly (rational arithmetic).
     Small N: the full tree.  Larger N: a random branch sample for M1 only.
M3.  Tightness examples: x1x2 = x3x4 = ... = 1 (t = N/2 quadrics, V one point); and the count
     of k-flats in V for random quadrics against the first-moment bound."""
import itertools, random
from fractions import Fraction as Fr
from math import comb

def rand_poly(N, d, x0):
    mons = [m for j in range(d + 1) for m in itertools.combinations(range(N), j)]
    p = [sum(1 << v for v in m) for m in mons if random.random() < 0.5]
    val = sum(1 for m in p if (x0 & m) == m) & 1
    if val: p = [m for m in p if m] if 0 in p else p + [0]      # flip the constant: x0 is a zero
    return p
def ev(p, x): return sum(1 for m in p if (x & m) == m) & 1
def span(gens):
    s = {0}
    for g in gens: s |= {x ^ g for x in s}
    return s
def cond(N, t, d, i): return N - i > t * sum((d - j) * comb(i, j) for j in range(d))

def run(N, t, d, seed, full):
    random.seed(seed); x0 = random.randrange(1 << N)
    polys = [rand_poly(N, d, x0) for _ in range(t)]
    V = frozenset(x for x in range(1 << N) if not any(ev(p, x) for p in polys))
    k = 0
    while cond(N, t, d, k): k += 1
    stats = {"nodes": 0, "odd": 0}
    final = {}
    def good(Uset):                     # representatives (minimum) of cosets of U inside V
        reps = set()
        for x in V:
            r = min(x ^ u for u in Uset)
            if r == x and all((x ^ u) in V for u in Uset): reps.add(x)
        return reps
    def rec(Ugens, weight):
        Uset = span(Ugens); G = good(Uset); i = len(Ugens)
        if not G: return
        stats["nodes"] += 1
        if i == k:
            for r in G:
                for u in Uset: final[r ^ u] = final.get(r ^ u, 0) + weight / (len(G) * len(Uset))
            return
        if len(G) % 2: stats["odd"] += 1; return
        pairs = Fr(len(G) * (len(G) - 1), 2); byW = {}
        for a, b in itertools.combinations(sorted(G), 2):
            Wset = frozenset(span(Ugens + [a ^ b]))
            byW.setdefault(Wset, []).append((a, b))
        for Wset, ps in byW.items():
            # the pairs with direction W are exactly the good W-cosets, each once
            cosets = {frozenset({a ^ u for u in Uset} | {b ^ u for u in Uset}) for a, b in ps}
            assert len(cosets) == len(ps) and all(len(c) == 2 * len(Uset) and c <= V for c in cosets)
            gen = next(g for g in (a ^ b for a, b in ps[:1]))
            GW = good(Wset)
            assert len(GW) == len(ps)
            rec(Ugens + [gen], weight * Fr(len(ps)) / pairs)
    if full:
        rec([], Fr(1))
        uniform = all(final.get(x, 0) == Fr(1, len(V)) for x in V) and set(final) <= set(V)
        return len(V), k, stats, uniform
    # sampled branches: parity only
    for _ in range(60):
        Ugens = []
        for i in range(k):
            Uset = span(Ugens); G = sorted(good(Uset))
            if not G: break
            stats["nodes"] += 1
            if len(G) % 2: stats["odd"] += 1; break
            a, b = random.sample(G, 2); Ugens = Ugens + [a ^ b]
    return len(V), k, stats, None

print("M1 / M2")
for N, t, d, full in ((6, 1, 2, True), (7, 1, 2, True), (7, 2, 2, True), (8, 2, 2, True), (8, 1, 3, True),
                      (9, 1, 2, False), (12, 2, 2, False), (14, 3, 2, False), (11, 1, 3, False)):
    for seed in range(3 if full else 2):
        nV, k, st, uni = run(N, t, d, 100 * N + 10 * t + seed, full)
        print(f"  N = {N}, t = {t}, d = {d}, seed {seed}: |V| = {nV}, k = {k}, {st['nodes']} nodes "
              f"{'(full tree)' if full else '(sampled)'}, odd counts {st['odd']}"
              + (f", final law uniform on V: {uni}" if full else ""))
        assert st["odd"] == 0 and (uni is None or uni)

print("M3")
N = 8
V = [x for x in range(1 << N) if all(((x >> (2 * i)) & 1) and ((x >> (2 * i + 1)) & 1) for i in range(N // 2))]
print(f"  x1x2 = x3x4 = ... = 1 on {N} bits: t = {N // 2} quadrics, |V| = {len(V)} (one point, odd): "
      f"condition at i = 0 is N > 2t: {cond(N, N // 2, 2, 0)}")
random.seed(5)
for N, t in ((8, 2), (8, 3), (8, 4), (10, 3), (10, 4), (10, 5)):
    x0 = random.randrange(1 << N); polys = [rand_poly(N, 2, x0) for _ in range(t)]
    V = frozenset(x for x in range(1 << N) if not any(ev(p, x) for p in polys))
    best = 0
    def grow(flat, dim, lo):
        global best
        best = max(best, dim)
        if dim == 4: return
        for u in range(lo, 1 << N):
            if u in span_dirs[0]: continue
            if all((y ^ u) in V for y in flat):
                old = span_dirs[0]; span_dirs[0] = old | {v ^ u for v in old}
                grow(flat | {y ^ u for y in flat}, dim + 1, u + 1)
                span_dirs[0] = old
                if best == 4: return
    for x in V:
        span_dirs = [{0}]
        grow(frozenset({x}), 0, 1)
    kk = 0
    while cond(N, t, 2, kk): kk += 1
    print(f"  random quadrics N = {N}, t = {t}: |V| = {len(V)}, largest flat inside V has dimension {best}; "
          f"guaranteed k = {kk}; first-moment ceiling about 2N/t = {2 * N / t:.1f}")
