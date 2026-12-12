#!/usr/bin/env python3
"""Project 224 (posts 20351197, 20351292): exact small-field checks for F(x) = (-1)^Tr(1/x) and the chart X = u/v.

I1  Translation estimate: |E_x prod_{a in A} F(x + a)| <= 4 m 2^(-n/2) for random sets A of m distinct shifts (n = 8, 10, 12).
I2  k-fold step: for subspace-invariant unit factors T_1 T_2 (k = 2) built at random, |E F T| against Delta (n = 10, h = 3).
I3  Operator norm: E_x ||M_x||_op^2 / D for M_x(u, v) = F(x + u + v), random h-dimensional U, V with U cap V = 0.
I4  The chart X = u/v (deg u < a, deg v < b, a + b = n + 1; X = u at v = 0): every x is covered; sum of squared
    multiplicities <= 2 (4b 2^(a+b) + 2^(2b) + 2^a); the collision quantity 2^n sum mu^2; X is linear in u at fixed v;
    1/X = v/u is linear in v at fixed u; for deg alpha <= a - b: alpha V inside U and 1/(X + alpha) = v/(u + alpha v).
I5  Random U containing W = sum alpha V_0: collision quantity for a few random U (small n)."""
import itertools, random
from math import sqrt
import numpy as np
random.seed(224)

def irreducible(n):
    def mulmod(a, b, mod):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> n: a ^= mod
        return r
    for low in range(1, 1 << n, 2):
        mod = (1 << n) | low; y = 2; ok = True
        for i in range(1, n + 1):
            y = mulmod(y, y, mod)
            if i < n and n % i == 0 and y == 2: ok = False; break
        if ok and y == 2:
            # confirm by checking x^(2^i) != x for all proper divisors handled above; accept
            return mod
class GF:
    def __init__(self, n):
        self.n = n; self.mod = irreducible(n); self.N = 1 << n
        self.exp = [0] * (2 * self.N); self.log = [0] * self.N
        g = None
        for cand in range(2, self.N):
            x = 1; seen = 0
            for i in range(self.N - 1):
                x = self.mul_slow(x, cand)
                if x == 1: seen = i + 1; break
            if seen == self.N - 1: g = cand; break
        x = 1
        for i in range(self.N - 1): self.exp[i] = x; self.log[x] = i; x = self.mul_slow(x, g)
        for i in range(self.N - 1, 2 * self.N): self.exp[i] = self.exp[i - (self.N - 1)]
        self.inv = [0] + [self.exp[(self.N - 1 - self.log[x]) % (self.N - 1)] for x in range(1, self.N)]
        tr = []
        for x in range(self.N):
            y = x; t = 0
            for _ in range(n): t ^= y; y = self.mul(y, y)
            tr.append(t & 1 if t in (0, 1) else None)
        assert None not in tr and sum(tr) == self.N // 2; self.tr = tr
        self.F = np.array([1 - 2 * tr[self.inv[x]] for x in range(self.N)], dtype=np.int64)
    def mul_slow(self, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> self.n: a ^= self.mod
        return r
    def mul(self, a, b):
        if a == 0 or b == 0: return 0
        return self.exp[self.log[a] + self.log[b]]
def rank(vs):
    basis = {}; r_ = 0
    for v in vs:
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; r_ += 1; break
    return r_
def span(vecs):
    out = [0]
    for v in vecs: out += [x ^ v for x in out]
    return out

print("I1")
for n in (8, 10, 12):
    K = GF(n); xs = np.arange(K.N); worst = 0.0
    for trial in range(300):
        m = random.randint(1, 8); A = random.sample(range(K.N), m); prod = np.ones(K.N, dtype=np.int64)
        for a in A: prod *= K.F[xs ^ a]
        worst = max(worst, abs(prod.mean()) / (4 * m * 2 ** (-n / 2)))
    print(f"  n = {n}: 300 random shift sets (m <= 8): largest |E prod F(x + a)| / (4 m 2^(-n/2)) = {worst:.3f} (<= 1)")
    assert worst <= 1
print("I2-I3")
K = GF(12); n = 12; xs = np.arange(K.N)
for h in (2, 3):
    D = 1 << h; ratios = []; corr = 0.0
    for trial in range(12):
        while True:
            bas = [random.randrange(1, K.N) for _ in range(2 * h)]
            if rank(list(bas)) == 2 * h: break
        U = span(bas[:h]); V = span(bas[h:]); acc = 0.0
        for x in random.sample(range(K.N), 300):
            M = np.array([[K.F[x ^ u ^ v] for v in V] for u in U], dtype=float); acc += np.linalg.norm(M, 2) ** 2
        ratios.append(acc / 300 / D)
        # a product of two unit factors, T_1 invariant under U, T_2 under V
        def invariant_signs(sub):
            rep = {}; out = np.zeros(K.N)
            for x in range(K.N):
                key = min(x ^ s for s in sub)
                if key not in rep: rep[key] = random.choice((-1.0, 1.0))
                out[x] = rep[key]
            return out
        T = invariant_signs(U) * invariant_signs(V); corr = max(corr, abs((K.F * T).mean()))
    Delta = (2.0 ** (2 - h) + 4 * 2.0 ** (2 - n / 2)) ** 0.25
    print(f"  n = 12, h = {h} (D = {D}): E_x ||M_x||_op^2 / D over 12 random pairs (U, V): mean {sum(ratios) / len(ratios):.2f}, max {max(ratios):.2f}; largest |E F T_1 T_2| for random invariant sign factors {corr:.4f} <= Delta = {Delta:.3f}")
    assert corr <= Delta

print("I4")
for n in (9, 12):
    K = GF(n); b = n // 3; a = n + 1 - b; mult = [0] * K.N
    for v in range(1, 1 << b):
        iv = K.inv[v]
        for u in range(1 << a): mult[K.mul(u if u < K.N else u ^ K.mod if (u >> n) else u, iv)] += 1
    for u in range(1 << a): mult[u if u < K.N else u ^ K.mod] += 1
    assert all(m_ > 0 for m_ in mult)
    S2 = sum(m_ * m_ for m_ in mult); bound = 2 * (4 * b * 2 ** (a + b) + 2 ** (2 * b) + 2 ** a); coll = 2 ** n * S2 / 2 ** (2 * (a + b))
    # linearity: X(u1 ^ u2, v) = X(u1, v) ^ X(u2, v); 1/X = v/u linear in v; poles
    lin = True
    for _ in range(300):
        v = random.randrange(1, 1 << b); u1, u2 = random.randrange(1 << (a - 1)), random.randrange(1 << (a - 1)); iv = K.inv[v]
        lin &= K.mul(u1 ^ u2, iv) == K.mul(u1, iv) ^ K.mul(u2, iv)
        u = random.randrange(1, 1 << (a - 1)); v1, v2 = random.randrange(1 << b), random.randrange(1 << b)
        lin &= K.mul(v1 ^ v2, K.inv[u]) == K.mul(v1, K.inv[u]) ^ K.mul(v2, K.inv[u])
        X = K.mul(u, iv); lin &= K.inv[X] == K.mul(v, K.inv[u])
        alpha = random.randrange(1, 1 << (a - b + 1)); av = K.mul(alpha, v); lin &= av < (1 << a)
        num = u ^ av
        if num and num < K.N: lin &= K.inv[X ^ alpha] == K.mul(v, K.inv[num])
    print(f"  n = {n}, a = {a}, b = {b}: all {K.N} field elements covered; sum of squared multiplicities {S2} <= bound {bound}; 2^n sum mu^2 = {coll:.3f} (<= n^2 = {n * n}); linearity of X in u, of 1/X in v, and 1/(X + alpha) = v/(u + alpha v) for deg alpha <= a - b: {lin}")
    assert S2 <= bound and lin

print("I5")
n = 12; K = GF(n); b = 4; a = n + 1 - b; hh = 1                    # toy: V_0 of dimension 2 inside V = polynomials of degree < b
V = list(range(1 << b)); V0 = [1, 2]; poles = random.sample(range(1, K.N), 2)
Wb = [K.mul(al, v0) for al in poles for v0 in V0]; t = rank(list(Wb))
vals = []
for trial in range(5):
    while True:
        extra = [random.randrange(1, K.N) for _ in range(a - t)]
        if rank(list(Wb) + extra) == a: break
    U = set(span([w for w in span_basis] if False else [])) if False else None
    basis = []
    for vct in list(Wb) + extra:
        if rank(basis + [vct]) > len(basis): basis.append(vct)
    Uset = set(span(basis)); assert len(Uset) == 1 << a
    mult = [0] * K.N
    for x in range(1, K.N):
        mult[x] = sum(1 for v in V[1:] if K.mul(x, v) in Uset)
    for u in Uset: mult[u] += 1
    mult[0] += (1 << b) - 1
    S2 = sum(m_ * m_ for m_ in mult); vals.append(2 ** n * S2 / 2 ** (2 * (a + b))); assert all(m_ > 0 for m_ in mult)
print(f"  n = 12, a = 9, b = 4, two random poles, W of dimension {t}: for 5 random U containing W every element is covered and 2^n sum mu^2 = {[round(v_, 2) for v_ in vals]} (bound n^2 = 144)")
