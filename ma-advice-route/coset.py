#!/usr/bin/env python3
"""Project 183, part B (post 20345595): exact small checks of the coset-degree condition.

P1  a^p + 2 b^p <= (a+b)^p for 0 <= b <= a, p = log2 3; and sum over a downset D of 2^|S| <= |D|^p.
P2  Greedy degree-ordered monomial basis on a point set T: it is a downset of size |T|, and the
    evaluation rank at degree <= s is the number of its members of size <= s.
P3  The weighted pairing: if g has support exactly T and degree <= dg on v variables, then
    H_a(T) + H_b(T) <= |T| whenever a + b + dg <= v - 1.
P4  The whole chain on small polynomials: f of degree <= R - h on R = 9 bits, a random direction U of
    dimension h = 4; coefficient functions f_B have degree <= R - h - |B|; T_j is the union of the
    supports of f_B with |B| >= j; H_t(T_j) <= #{S in D : |S| >= j - t} <= 2^(t-j) |T_j|^p.
P5  Projection: the weight <= t points are independent for degree <= t; every nonzero function of
    degree d on 4 bits has weight >= 2^(4-d) (all 65,535 functions).
P6  The arithmetic of the final bound."""
import itertools, random
from math import log2, comb, sqrt, floor
random.seed(183)
p3 = log2(3)
def reduce_basis(vs):
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return basis
def monos_by_degree(v): return sorted(range(1 << v), key=lambda m: (bin(m).count("1"), m))
def evalvec(m, T): return sum(1 << i for i, y in enumerate(T) if y & m == m)
def greedy(T, v):
    basis = []; D = []
    for m in monos_by_degree(v):
        x = evalvec(m, T)
        for b in basis: x = min(x, x ^ b)
        if x: basis.append(x); D.append(m)
        if len(D) == len(T): break
    return D
def H(T, v, s): return len(reduce_basis([evalvec(m, T) for m in range(1 << v) if bin(m).count("1") <= s]))
def anf(table, v):
    a = list(table)
    for i in range(v):
        for x in range(1 << v):
            if (x >> i) & 1: a[x] ^= a[x ^ (1 << i)]
    return a
def rand_poly_table(v, deg, dens=0.5):
    co = [1 if (bin(m).count("1") <= deg and random.random() < dens) else 0 for m in range(1 << v)]
    return anf(co, v)                                           # the Moebius transform is an involution: coefficients -> values

print("P1")
for a in range(1, 400):
    for b in range(0, a + 1): assert a ** p3 + 2 * b ** p3 <= (a + b) ** p3 * (1 + 1e-12)
cnt = 0; worst = 0.0
for trial in range(300):
    v = random.randint(3, 8); gens = [random.getrandbits(v) for _ in range(random.randint(1, 6))]; D = set()
    for g in gens:
        s = g
        while True:
            D.add(s)
            if s == 0: break
            s = (s - 1) & g
    tot = sum(2 ** bin(s).count("1") for s in D); assert tot <= len(D) ** p3 * (1 + 1e-12); worst = max(worst, tot / len(D) ** p3); cnt += 1
print(f"  the two-point inequality for 1 <= a < 400, 0 <= b <= a; {cnt} random downsets: sum of 2^|S| <= |D|^(log2 3) (largest ratio {worst:.3f}; equality for cubes)")

print("P2")
cnt = 0
for trial in range(120):
    v = random.randint(4, 7); T = random.sample(range(1 << v), random.randint(1, 1 << (v - 1))); D = greedy(T, v)
    assert len(D) == len(T)
    Ds = set(D)
    for m in D:
        for i in range(v):
            if (m >> i) & 1: assert m ^ (1 << i) in Ds
    for s in range(v + 1): assert H(T, v, s) == sum(1 for m in D if bin(m).count("1") <= s)
    assert sum(2 ** bin(m).count("1") for m in D) <= len(D) ** p3 * (1 + 1e-12); cnt += 1
print(f"  {cnt} random point sets (4 to 7 variables): the greedy basis is a downset of size |T|, and H_s(T) = number of its members of size <= s for every s")

print("P3")
cnt = 0; tight = 0
for trial in range(200):
    v = random.randint(5, 8); dg = random.randint(1, v - 2); g = rand_poly_table(v, dg, random.choice((0.2, 0.5)))
    T = [y for y in range(1 << v) if g[y]]
    if not T: continue
    Hs = [H(T, v, s) for s in range(v + 1)]
    for a in range(v):
        for b in range(v):
            if a + b + dg <= v - 1:
                assert Hs[a] + Hs[b] <= len(T); tight += (Hs[a] + Hs[b] == len(T)); cnt += 1
print(f"  {cnt} (g, a, b) cases with a + b + deg g <= v - 1: H_a(T) + H_b(T) <= |T| on T = supp g (equality in {tight})")

print("P4")
R, h = 9, 4; vq = R - h; cnt = 0; nontriv = 0
def rand_invertible(n):
    while True:
        rows = [random.getrandbits(n) for _ in range(n)]
        if len(reduce_basis(rows)) == n: return rows
for trial in range(60):
    f = rand_poly_table(R, R - h, random.choice((0.02, 0.1, 0.5)))
    L = rand_invertible(R)                                       # new coordinates (y, z): x = L (y, z); U = image of the z part
    def lin(w):
        x = 0
        for i in range(R):
            if (w >> i) & 1: x ^= L[i]
        return x
    F2 = [f[lin(w)] for w in range(1 << R)]                      # w = y | z << vq
    co = anf(F2, R)
    fB = {}
    for m in range(1 << R):
        if co[m]:
            B = m >> vq; fB.setdefault(B, set()).add(m & ((1 << vq) - 1))
    for B, ms in fB.items(): assert max(bin(m).count("1") for m in ms) <= R - h - bin(B).count("1")
    dy = []
    for y in range(1 << vq):
        sub = anf([F2[y | (z << vq)] for z in range(1 << h)], h); dy.append(max((bin(z).count("1") for z in range(1 << h) if sub[z]), default=-1))
    for j in range(1, h + 1):
        T = [y for y in range(1 << vq) if dy[y] >= j]
        supp = set()
        for B, ms in fB.items():
            if bin(B).count("1") >= j:
                tab = anf([1 if m in ms else 0 for m in range(1 << vq)], vq); supp |= {y for y in range(1 << vq) if tab[y]}
        assert supp == set(T)
        if not T: continue
        D = greedy(T, vq)
        for t in range(0, j):
            lhs = H(T, vq, t); mid = sum(1 for m in D if bin(m).count("1") >= j - t)
            assert lhs <= mid <= 2 ** (t - j) * len(T) ** p3 * (1 + 1e-12); cnt += 1; nontriv += (mid < len(T))
print(f"  60 polynomials of degree <= 5 on 9 bits, random 4-dimensional directions: deg f_B <= R - h - |B|; T_j = union of supports; {cnt} (j, t) cases of H_t(T) <= #{{S in D: |S| >= j - t}} <= 2^(t-j) |T|^(log2 3) ({nontriv} with the middle term below |T|)")

print("P5")
for (v, t) in ((6, 2), (8, 3), (9, 2)):
    ball = [y for y in range(1 << v) if bin(y).count("1") <= t]; assert H(ball, v, t) == len(ball) == sum(comb(v, i) for i in range(t + 1))
mins = {}
for tab in range(1, 1 << 16):
    tt = [(tab >> x) & 1 for x in range(16)]; a = anf(tt, 4); d = max(bin(m).count("1") for m in range(16) if a[m]); w = bin(tab).count("1")
    mins[d] = min(mins.get(d, 99), w)
assert all(mins[d] == 2 ** (4 - d) for d in range(5))
print(f"  the weight <= t points are independent at degree <= t (three cases); least weight of a nonzero function of degree d on 4 bits: {dict(sorted(mins.items()))} = 2^(4-d)")

print("P6")
print(f"  5 / log2(3) = {5 / p3:.4f}; 5 / log2(3) - 1 = {5 / p3 - 1:.4f}")
for lg in (10, 20, 40, 80):
    n = 2 ** lg; t = n // lg; j = floor(2 * n - n / sqrt(lg)); Rh = n ** 4 - n * n + n
    logball = t * log2(Rh / t); out = n + j - 1
    bound = (logball - 1 + j - t) / p3
    print(f"  n = 2^{lg}: log2 of the ball rank >= {logball / n:.4f} n; points outside T at most 2^({out / n:.4f} n); log2 |T| >= {bound / n:.4f} n")
