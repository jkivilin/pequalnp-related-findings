#!/usr/bin/env python3
"""Project 179, part A (post 20343846): the squarefree-monomial lift, exact small checks.

G1  Lift identity: v_s(F_z(r)) = A(v_s(z)) v_s(r) for all z, r, with A built by formal
    multiplication and Boolean reduction, linear in the N_s(h) parameters.
G2  Rank: column span of A(v_s(z)) = span of the lifted values; if the linear part of
    r -> F_z(r) has rank rho, the lifted rank is exactly N_s(rho) (so <= N_s(h) for rho <= h).
G3  The selector end to end with the algorithm of 20343309 (my implementation from project
    174, lemma_core.py) at D = d = N_s(h): a functional vanishing on the returned space, an
    inclusion-minimal monomial, the word y; then exactly, over all z and r: no z of rank
    <= h produces y, every other z has probability <= 2^(-h-1), the sum is <= 1/2.
    Instances have k < (h+1)^2, below the range of the unlifted selector.
G4  Arithmetic: the least k with N_s(k) > N_s(h)^2 against 8 h^2 / s."""
import itertools, random, sys
from math import comb, log2
from fractions import Fraction as Fr
sys.path.insert(0, ".")
from lemma_core import reduce_basis, in_span, rank, nullspace_functionals, dot, algorithm
random.seed(179)
par = lambda x: bin(x).count("1") & 1
def N(s, a): return sum(comb(a, i) for i in range(s + 1))
def monos(a, s): return [sum(1 << i for i in S) for deg in range(s + 1) for S in itertools.combinations(range(a), deg)]
def vs(x, ms): return sum((1 << i) for i, m in enumerate(ms) if m & x == m)

def make_instance(h, k, w, plant):
    """coordinate i of F: dict (zmask with <= 1 bit, rmask with <= 1 bit) -> 1; affine in z and in r separately"""
    if plant:                                                    # A(1,z) = A0 + sum z_i A_i with A0 of rank 2 and each A_i of rank 1
        def rank1(): u = random.getrandbits(k) | 1; a = random.getrandbits(w) | 1; return [(u if (a >> j) & 1 else 0) for j in range(w)]
        A0 = [x ^ y for x, y in zip(rank1(), rank1())]; Ai = [rank1() for _ in range(h)]
    else:
        A0 = [random.getrandbits(k) for _ in range(w)]; Ai = [[random.getrandbits(k) for _ in range(w)] for _ in range(h)]
    b0 = random.getrandbits(k); bi = [random.getrandbits(k) for _ in range(h)]
    F = []
    for i in range(k):
        P = {}
        def add(zm, rm):
            P[(zm, rm)] = P.get((zm, rm), 0) ^ 1
        if (b0 >> i) & 1: add(0, 0)
        for l in range(h):
            if (bi[l] >> i) & 1: add(1 << l, 0)
        for j in range(w):
            if (A0[j] >> i) & 1: add(0, 1 << j)
            for l in range(h):
                if (Ai[l][j] >> i) & 1: add(1 << l, 1 << j)
        F.append({key for key, v in P.items() if v})
    return F, A0, Ai, b0, bi
def evalF(inst, z, r):
    F, A0, Ai, b0, bi = inst; out = b0
    for l in range(len(bi)):
        if (z >> l) & 1: out ^= bi[l]
    for j in range(len(A0)):
        if (r >> j) & 1:
            out ^= A0[j]
            for l in range(len(Ai)):
                if (z >> l) & 1: out ^= Ai[l][j]
    return out
def linrank(inst, z):
    F, A0, Ai, b0, bi = inst; cols = []
    for j in range(len(A0)):
        c = A0[j]
        for l in range(len(Ai)):
            if (z >> l) & 1: c ^= Ai[l][j]
        cols.append(c)
    return rank(cols)
def pmul(P, Q):
    out = set()
    for (z1, r1) in P:
        for (z2, r2) in Q: out ^= {(z1 | z2, r1 | r2)}           # Boolean reduction: x^2 = x
    return out
def lift(inst, h, k, w, s):
    F = inst[0]; my = monos(k, s); mz = monos(h, s); mr = monos(w, s)
    zi = {m: i for i, m in enumerate(mz)}; ri = {m: i for i, m in enumerate(mr)}
    C = [[0] * len(mz) for _ in range(len(mr))]                 # C[column = r-monomial][parameter = z-monomial] = bitmask over y-monomials
    for row, m in enumerate(my):
        P = {(0, 0)}
        for i in range(k):
            if (m >> i) & 1: P = pmul(P, F[i])
        for (zm, rm) in P: C[ri[rm]][zi[zm]] ^= 1 << row
    return C, my, mz, mr

print("G1, G2, G3")
stats = []
for trial in range(10):
    h, k, w, s = (3, 10, 5, 2) if trial < 8 else (2, 6, 5, 2)
    inst = make_instance(h, k, w, plant=(trial % 4 != 3))
    C, my, mz, mr = lift(inst, h, k, w, s); d = len(mz); D = N(s, h); assert d == D and len(my) == N(s, k) > D * d and k < (h + 1) ** 2
    lows = []; ranks = {}
    for z in range(1 << h):
        pi = vs(z, mz); cols = []
        for c in range(len(mr)):
            v = 0
            for j in range(d):
                if (pi >> j) & 1: v ^= C[c][j]
            cols.append(v)
        vals = []
        for r in range(1 << w):
            y = evalF(inst, z, r); ly = vs(y, my); vr = vs(r, mr); acc = 0
            for c in range(len(mr)):
                if (vr >> c) & 1: acc ^= cols[c]
            assert acc == ly; vals.append(ly)                    # G1
        cb = reduce_basis(cols); vb = reduce_basis(vals)
        assert len(cb) == len(vb) and all(in_span(vb, c) for c in cols)      # G2: same span
        rho = linrank(inst, z); assert len(cb) == N(s, rho); ranks[rho] = ranks.get(rho, 0) + 1
        if rho <= h: lows.append(z)
    V, U = algorithm(C, len(my), d, D); assert len(V) <= D * d
    funcs = nullspace_functionals(V, len(my)); assert funcs
    phi = funcs[0]; support = [my[i] for i in range(len(my)) if (phi >> i) & 1]
    y = min(support, key=lambda m: bin(m).count("1"))           # a monomial of least degree is inclusion-minimal
    assert par(phi & vs(y, my)) == 1                             # the polynomial is 1 at the indicator
    total = Fr(0)
    for z in range(1 << h):
        hits = sum(1 for r in range(1 << w) if evalF(inst, z, r) == y); p = Fr(hits, 1 << w)
        if z in lows: assert hits == 0
        else: assert p <= Fr(1, 2 ** (h + 1))
        total += p
    assert total <= Fr(1, 2)
    stats.append((h, k, len(lows), dict(sorted(ranks.items())), len(V), float(total)))
for st in stats: print(f"  h = {st[0]}, k = {st[1]} < (h+1)^2 = {(st[0] + 1) ** 2}: {st[2]} low-rank z of {2 ** st[0]} (ranks {st[3]}); returned dimension {st[4]} <= {N(2, st[0]) ** 2} < N_2(k) = {N(2, st[1])}; sum over z of Pr[y] = {st[5]:.4f}")
print("  in all 10 instances: lift identity for all z, r; column span = value span; lifted rank = N_s(rank); y never produced by a low-rank z; sum <= 1/2")

print("G4")
def kmin(h, s):
    lo, hi = s, 16 * h * h + 16
    while lo < hi:
        mid = (lo + hi) // 2
        if N(s, mid) > N(s, h) ** 2: hi = mid
        else: lo = mid + 1
    return lo
for h in (10, 100, 1000):
    for s in sorted({1, 2, 4, 8, h // 4, h}):
        if s > h: continue
        km = kmin(h, s); assert km <= 8 * h * h / s + 1
        print(f"  h = {h}, s = {s}: least k = {km}; 8h^2/s = {8 * h * h / s:.0f}; (h+1)^2 = {(h + 1) ** 2}")
n = 64; h = n * n; s = int(n / log2(n)); print(f"  n = {n}, h = n^2 = {h}, s = {s}: least k = {kmin(h, s)}; 8h^2/s = {8 * h * h // s}; n^3 log2 n = {n ** 3 * 6}; log2 N_s(h) = {log2(N(s, h)):.0f}")
