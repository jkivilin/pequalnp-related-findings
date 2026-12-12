#!/usr/bin/env python3
"""Exact small checks for project 126 (selector tables).

F = GF(q), q = 2^m; pi = the low log2(K) bits of a field element.
Part 1.  The centered graph vectors g_y(a, z) = 1[z = pi(a*y)] - 1/K, y in F, are pairwise
orthogonal over (a, z) in F x [K] and have squared norm q(1 - 1/K).  Exact, several (q, K).
Part 2.  Bessel list bound: for any function c : F -> [K] and any theta > 0,
#{y : |Pr_a[c(a) = pi(a*y)] - 1/K| >= theta} <= (1 - 1/K)^2 / theta^2.  Exact on random and
adversarial c; in particular a c that never equals pi(a*y0) pins y0 into a list of <= (K-1)^2.
Part 3.  Parameter fit: with m = 12*ceil(log2(k+1)), n = m(k+1), K = 2^ceil(log2 n),
delta = 1/n, L = 4K^2/delta^2, eta = delta/8: the least k (a power of two) from which
q > 2kL/eta^2 (list recovery) and (2L/eta)*k/(q-1) <= delta/20 (false candidates).
Part 4.  Toy reconstruction (illustration only; toy parameters, not the asymptotic ones):
k = 2, q = 16, K = 2.  W a random table, P its multilinear extension, G(x,a) = pi(a*P(x)).
A selector C that differs from G on all but a small random fraction of inputs.  For Boolean
targets v and random anchors u: lists per line point, all polynomials of degree <= k hitting
the lists on >= eta of the points, value check at the anchor, output if unique.  Reports the
rates of correct / wrong / abstain outputs."""
import itertools, random
from fractions import Fraction as Fr
from math import ceil, log2

IRR = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}
def mk(m):
    def mul(a, b):
        r = 0
        for i in range(m):
            if (b >> i) & 1: r ^= a << i
        for i in range(2 * m - 2, m - 1, -1):
            if (r >> i) & 1: r ^= IRR[m] << (i - m)
        return r
    return mul

print("Part 1")
for m, K in ((2, 2), (2, 4), (3, 2), (3, 4), (3, 8), (4, 2), (4, 4), (4, 8), (5, 4)):
    q = 1 << m; mul = mk(m); pi = lambda w: w & (K - 1)
    g = [[Fr(1 if z == pi(mul(a, y)) else 0) - Fr(1, K) for a in range(q) for z in range(K)]
         for y in range(q)]
    for y in range(q):
        assert sum(v * v for v in g[y]) == q * (1 - Fr(1, K))
        for y2 in range(y):
            assert sum(u * v for u, v in zip(g[y], g[y2])) == 0
    print(f"  q = {q}, K = {K}: {q} vectors pairwise orthogonal, squared norm q(1 - 1/K)")

print("Part 2")
random.seed(5); tested = 0; pinned = []
for m, K in ((3, 2), (4, 2), (4, 4), (5, 4), (5, 8)):
    q = 1 << m; mul = mk(m); pi = lambda w: w & (K - 1)
    for trial in range(300):
        if trial % 3 == 0:
            y0 = random.randrange(q)       # avoid pi(a*y0) at every a
            c = [random.choice([z for z in range(K) if z != pi(mul(a, y0))]) for a in range(q)]
        else:
            c = [random.randrange(K) for _ in range(q)]
        agree = [Fr(sum(1 for a in range(q) if c[a] == pi(mul(a, y))), q) for y in range(q)]
        for theta in (Fr(1, 2 * K), Fr(1, K), Fr(1, 4), Fr(1, 8)):
            cnt = sum(1 for y in range(q) if abs(agree[y] - Fr(1, K)) >= theta)
            assert cnt * theta * theta <= (1 - Fr(1, K)) ** 2
        if trial % 3 == 0:
            zero = sum(1 for y in range(q) if agree[y] == 0)
            assert 1 <= zero <= (K - 1) ** 2
            pinned.append(zero)
        tested += 1
print(f"  {tested} functions c: the Bessel count bound holds for every threshold; a c avoiding "
      f"pi(a*y0) everywhere leaves at most (K-1)^2 values with agreement 0 (largest seen {max(pinned)})")

print("Part 3")
for e in range(1, 40):
    k = 1 << e
    m = 12 * ceil(log2(k + 1)); q = 1 << m; n = m * (k + 1); K = 1 << ceil(log2(n))
    L = 4 * K * K * n * n; inv_eta = 8 * n
    ok1 = q > 2 * k * L * inv_eta ** 2
    ok2 = 20 * n * (2 * L * inv_eta) * k <= q - 1
    if ok1 and ok2:
        print(f"  both conditions hold from k = 2^{e} on (n = {n}, K = {K}, q = 2^{m}); "
              f"q / (2kL/eta^2) = {q / (2 * k * L * inv_eta ** 2):.3g}")
        break
    last = (e, ok1, ok2)
else:
    print("  not reached below k = 2^40", last)

print("Part 4")
m, k, K = 4, 2, 2; q = 1 << m; mul = mk(m); pi = lambda w: w & 1
random.seed(12)
W = {v: random.randrange(2) for v in itertools.product((0, 1), repeat=k)}
def P(x):
    tot = 0
    for v, wv in W.items():
        if wv:
            term = 1
            for xi, vi in zip(x, v): term = mul(term, xi if vi else xi ^ 1)
            tot ^= term
    return tot
pts = list(itertools.product(range(q), repeat=k))
Ptab = {x: P(x) for x in pts}
assert all(Ptab[v] == W[v] for v in W)
noise = 0.05
C = {(x, a): (pi(mul(a, Ptab[x])) ^ 1) if random.random() > noise else random.randrange(2)
     for x in pts for a in range(q)}
agree_all = sum(1 for (x, a), c in C.items() if c == pi(mul(a, Ptab[x]))) / len(C)
thr = Fr(3, 8)                                   # (1 - delta/2)/K with delta = 1/2
lists = {x: [y for y in range(q) if Fr(sum(1 for a in range(q) if C[(x, a)] == pi(mul(a, y))), q) <= thr]
         for x in pts}
polys = list(itertools.product(range(q), repeat=k + 1))
def ev(cf, s):
    r = 0
    for c in reversed(cf): r = mul(r, s) ^ c
    return r
eta_pts = 12                                     # hit the lists on at least 12 of the 16 points
res = {"correct": 0, "wrong": 0, "abstain": 0}; lmax = max(len(l) for l in lists.values())
for v in W:
    for trial in range(60):
        u = random.choice([x for x in pts if x != v])
        d = tuple(ui ^ vi for ui, vi in zip(u, v))
        lead = next(c for c in d if c)           # canonical direction: first nonzero coordinate 1
        inv = next(z for z in range(1, q) if mul(z, lead) == 1)
        w = tuple(mul(inv, c) for c in d)
        line = [tuple(vi ^ mul(s, wi) for vi, wi in zip(v, w)) for s in range(q)]
        su = line.index(u)
        cands = [cf for cf in polys if sum(1 for s in range(q) if ev(cf, s) in lists[line[s]]) >= eta_pts]
        passing = [cf for cf in cands if ev(cf, su) == Ptab[u]]
        if len(passing) == 1:
            res["correct" if ev(passing[0], 0) == W[v] else "wrong"] += 1
        else: res["abstain"] += 1
print(f"  k = {k}, q = {q}, K = {K}: selector agrees with G on {agree_all:.3f} of the inputs; "
      f"largest list {lmax}; over {sum(res.values())} (target, anchor) pairs: {res}")

print("Part 5")
# Agreement of any selector C with a direct product G = (f_1(x), ..., f_t(x)) equals
# 2^-t * sum over S of E[(-1)^(sum_{i in S} (C_i + G_i))].  Exact, random C and G on few bits.
random.seed(2); cases = 0
for nb, t in ((4, 2), (6, 2), (6, 3)):
    for trial in range(40):
        N = 1 << nb
        Cv = [random.randrange(1 << t) for _ in range(N)]
        blocks = [list(range(i * (nb // t), (i + 1) * (nb // t))) for i in range(t)]
        Gv = [sum((sum((x >> b) & 1 for b in blocks[i]) & 1) << i for i in range(t)) for x in range(N)]
        lhs = Fr(sum(1 for x in range(N) if Cv[x] == Gv[x]), N)
        rhs = Fr(0)
        for S in range(1 << t):
            rhs += Fr(sum((-1) ** bin((Cv[x] ^ Gv[x]) & S).count("1") for x in range(N)), N)
        assert lhs == rhs / (1 << t); cases += 1
print(f"  the expansion of the agreement with a direct product of block parities: {cases} random selectors, exact")
