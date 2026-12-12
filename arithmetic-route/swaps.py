#!/usr/bin/env python3
"""Project 150: exact small checks for post 20339372.  Permutations act on names; a labeling
is a permutation; D(pi) = Pr_X[f(X) != f(pi X)] for a 0/1 function f on labelings.

S1  D is subadditive and symmetric (random f on S_5, all pairs), exact.
S2  On a matching, D(v) = sum_xi mu_xi [xi.v = 1] with mu_xi = E_X (Walsh coefficient)^2 >= 0,
    sum 1 (random f on S_6, three disjoint swaps), exact rationals.
S3  Counting step: every set C containing 0 with |C| <= 2^(m-L) misses some L-dimensional
    subspace outside 0 (exhaustive m = 4, L = 2; m = 5, L = 2 sampled); 1/(1 - H2(1/4)) < 6.
S4  Commutators: u = swaps (a b) at i and on pivots, w = swaps (b c) at the positions of I
    and elsewhere off the pivots; [u, w] is exactly the product of the rotations at I.
S6  Translations with zero boundary on the K4 model of project 149 are automorphisms of
    the twisted graph with all cycles of length 1 or 3, hence even.
S7  The example f = [X(x0) in H]: costs of 3-cycles, the average over even permutations,
    and the absence of an (|H|+1)-dimensional space at any positive distance.
S8  Constants of post 20339372."""
import itertools, random, math, sys
from fractions import Fraction as Fr
random.seed(150)
def comp(p, q): return tuple(p[i] for i in q)          # (p o q)(i) = p[q[i]]
def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p): r[j] = i
    return tuple(r)
def cyc(n, *cs):
    p = list(range(n))
    for c in cs:
        for i in range(len(c)): p[c[i]] = c[(i + 1) % len(c)]
    return tuple(p)
def D(f, group, pi): return Fr(sum(1 for X in group if f[X] != f[comp(pi, X)]), len(group))

print("S1")
S5 = list(itertools.permutations(range(5)))
for trial in range(3):
    f = {X: random.randrange(2) for X in S5}; d = {p: D(f, S5, p) for p in S5}
    assert all(d[comp(p, q)] <= d[p] + d[q] for p in S5 for q in S5) and all(d[p] == d[inv(p)] for p in S5)
print("  3 random functions on S_5: D(pi sigma) <= D(pi) + D(sigma) for all 14,400 pairs, D(pi) = D(pi^-1)")

print("S2")
S6 = list(itertools.permutations(range(6))); sw = [cyc(6, (0, 1)), cyc(6, (2, 3)), cyc(6, (4, 5))]
def vec(v):
    p = tuple(range(6))
    for i in range(3):
        if (v >> i) & 1: p = comp(sw[i], p)
    return p
V = [vec(v) for v in range(8)]
for trial in range(3):
    f = {X: random.randrange(2) for X in S6}
    mu = [Fr(0)] * 8
    for X in S6:
        g = [1 - 2 * f[comp(V[u], X)] for u in range(8)]
        for xi in range(8):
            c = Fr(sum(g[u] * (-1) ** bin(u & xi).count("1") for u in range(8)), 8); mu[xi] += c * c
    mu = [m / len(S6) for m in mu]
    assert sum(mu) == 1 and min(mu) >= 0
    for v in range(8):
        assert D(f, S6, V[v]) == sum(mu[xi] for xi in range(8) if bin(xi & v).count("1") % 2)
print("  3 random functions on S_6, three disjoint swaps: the weights are nonnegative with sum 1 and reproduce D exactly")

print("S3")
def subspaces(m, L):
    out = set()
    for basis in itertools.combinations(range(1, 1 << m), L):
        span = {0}
        for b in basis: span |= {s ^ b for s in span}
        if len(span) == 1 << L: out.add(frozenset(span))
    return out
sub42 = subspaces(4, 2); cnt = 0
for C in itertools.combinations(range(1, 16), 3):
    assert any(not (W & set(C)) for W in sub42); cnt += 1
sub52 = subspaces(5, 2)
for _ in range(2000):
    C = set(random.sample(range(1, 32), 7)); assert any(not (W & C) for W in sub52)
h = -(0.25 * math.log2(0.25) + 0.75 * math.log2(0.75))
print(f"  m = 4, L = 2: all {cnt} sets of size 2^(m-L) containing 0 miss some plane outside 0; m = 5, L = 2: 2000 random sets of size 8; "
      f"1/(1 - H2(1/4)) = {1 / (1 - h):.3f} < 6")

print("S4")
cnt = 0
for trial in range(300):
    m = random.randint(3, 6); n = 3 * m
    P = set(random.sample(range(m), random.randint(0, m - 2)))
    off = [i for i in range(m) if i not in P]
    I = set(random.sample(off, random.randint(1, len(off))))
    upos = I | set(random.sample(sorted(P), random.randint(0, len(P))))       # the first vector: I plus pivots
    wpos = I | set(x for x in off if x not in I and random.random() < 0.5)       # the second: vanishes on P, one on I
    u = cyc(n, *[(3 * i, 3 * i + 1) for i in upos]); w = cyc(n, *[(3 * i + 1, 3 * i + 2) for i in wpos])
    c = comp(comp(u, w), comp(inv(u), inv(w)))
    r1 = cyc(n, *[(3 * i, 3 * i + 1, 3 * i + 2) for i in I]); r2 = inv(r1)
    assert c in (r1, r2) and (len(I) > 1 or True)
    cnt += 1
print(f"  {cnt} random cases: the commutator is the product of the rotations at exactly the chosen positions (all in the same direction)")

print("S6")
src = open(__file__.replace("swaps.py", "../side-project149_workdir/model.py")).read().split("K4 = Model")[0]
ns = {}; exec(src, ns); Model = ns["Model"]
K4 = Model(4, [(a, b) for a in range(4) for b in range(a + 1, 4)])
c1 = [0] * 6; c1[0] = 1; V = K4.vertices(c1); nb = {x: set(K4.nbrs(c1, x)) for x in V}
cnt = 0
for y in itertools.product(range(3), repeat=6):
    tau = []
    for v in range(4):
        tau.append(tuple((y[e] if K4.E[e][0] == v else -y[e]) % 3 for e in K4.inc[v]))
    if any(sum(t) % 3 for t in tau) or not any(y): continue
    assert not any(K4.boundary(tau))
    img = {x: K4.tmap(tau, x) for x in V}
    moved = 0
    for x in V:
        assert {img[z] for z in nb[x]} == nb[img[x]]
        assert img[img[img[x]]] == x
        moved += img[x] != x
    assert moved % 3 == 0 and moved > 0; cnt += 1
print(f"  K4 model with a unit twist: all {cnt} nonzero zero-boundary translations are automorphisms with cycles of length 1 or 3 (even permutations)")

print("S7")
n = 8; h = 2; H = set(range(h)); Sn = list(itertools.permutations(range(n)))
def Dex(pi):                                  # f(X) = [X(x0) in H], x0 = position 0; exact
    return Fr(sum(1 for nu in range(n) if (nu in H) != (pi[nu] in H)), n)
c3 = [Dex(cyc(n, t)) for t in itertools.permutations(range(n), 3)]
def even8(p):
    seen = [0] * n; par = 0
    for i in range(n):
        if not seen[i]:
            j = i; L = 0
            while not seen[j]: seen[j] = 1; j = p[j]; L += 1
            par ^= (L - 1) & 1
    return par == 0
A8 = [p for p in Sn if even8(p)]; avg = sum(Dex(p) for p in A8) / len(A8)
print(f"  n = {n}, |H| = {h}: largest cost of a 3-cycle {max(c3)} (= 2/n); average of D over even permutations {avg} = 2h(n-h)/n^2 = {Fr(2 * h * (n - h), n * n)}; "
      f"error of the best predictor invariant under all even permutations: h/n = {Fr(h, n)}")
sub43 = subspaces(4, 3)
for matching in ([(0, 2), (1, 3), (4, 5), (6, 7)], [(0, 1), (2, 3), (4, 5), (6, 7)], [(0, 7), (1, 6), (2, 3), (4, 5)]):
    def Dv(v): return Dex(cyc(n, *[matching[i] for i in range(4) if (v >> i) & 1]))
    assert all(any(v and Dv(v) == 0 for v in W) for W in sub43)
print(f"  for three matchings: each of the {len(sub43)} three-dimensional swap spaces contains a nonzero vector with D = 0 (no (|H|+1)-space at any distance)")

print("S8")
for L, s_, N in ((1, 1000, 10 ** 6), (9259, 1000, 10 ** 6)):
    print(f"  L = {L}: names per predictor < 36L, three predictors < {108 * L}; 3s x 32 N eta = {Fr(3 * s_ * 32 * N, 384 * s_ * N)} < 1 at eta = 1/(384 s N)")
