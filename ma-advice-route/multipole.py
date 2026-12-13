#!/usr/bin/env python3
"""Project 237 (post 20352366): exact small-n moment computations (self-contained).

K = GF(2^n); P_a = Tr sum_{i=1..t} a_i X^(2^i+1), alternating polar B_a (n x n over GF(2) in a fixed basis).
 Q1  Radical of B_a: dimension <= 2t for every nonzero a (n = 6, 8, 10 with t = 1 exhaustively; t = 2 exhaustive for
     n = 6 and sampled for n = 8, 10).
 Q2  Algebra: 2 d(s) - d(2s - j) = s^2 + j(n - 2s) + C(j,2) and
     j(i-j) + (s-j)(n-2s+i) - s(n-s) + s^2 + j(n-2s) + C(j,2) = s i - j(j+1)/2, for all small integers (doubled).
 Q3  The joint probability: for ALL alternating M on 6 bits (32768), s = 1, 2 and several pairs a != b:
     E X_a = [n, s] 2^(-d(s)) and E X_a X_b = sum over pairs (U, V) of [compatible] 2^(-d(dim(U+V))) exactly, where
     compatible means U perp V for B_a + B_b and U n V inside ker(B_a + B_b).
 Q4  E X_a X_b / mu^2 from the (U, V) formula for n = 6, 8, 10 (s = 1), n = 6, 8 (s = 2), t = 1, 2, against the
     bound of the post 1 + sum_{i >= 1} 16 2^(-i(n-s-2t+i)) sum_j 16 2^(s i - j(j+1)/2).
 Q5  Nullity of a uniform alternating matrix on 6 bits: P(nullity >= k) <= 4 2^(-C(k,2)) and the truncated mean.
 Q6  Worst case, t = 1: over all alternating M on 6 bits, the largest nullity of M + B_a over all 64 scalars a; and
     for M = polar of Tr(c X^5) on 8 and 10 bits, the largest nullity over all scalars a (claimed <= 2t + 2 = 4)."""
import itertools, random
from fractions import Fraction as Fr
from math import comb
random.seed(237)
class GF:
    def __init__(self, n):
        self.n = n; self.N = 1 << n
        for low in range(1, self.N, 2):
            self.mod = self.N | low
            if self._irr(): break
        self.tr = [self._trace(x) for x in range(self.N)]
    def mul(self, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> self.n: a ^= self.mod
        return r
    def _irr(self):
        y = 2
        for i in range(1, self.n + 1):
            y = self.mul(y, y)
            if i < self.n and self.n % i == 0 and y == 2: return False
        return y == 2
    def frob(self, x, k):
        for _ in range(k): x = self.mul(x, x)
        return x
    def _trace(self, x):
        s = 0; y = x
        for _ in range(self.n): s ^= y; y = self.mul(y, y)
        return s & 1
    def polar(self, a):
        """a = (a_1, .., a_t): rows of B_a as bit masks, B(e_i, e_j) = Tr sum_k a_k (e_i^(2^k) e_j + e_i e_j^(2^k))."""
        n = self.n; rows = [0] * n; fr = [[self.frob(1 << i, k) for i in range(n)] for k in range(len(a) + 1)]
        for i in range(n):
            for j in range(n):
                v = 0
                for k, ak in enumerate(a, start=1):
                    if ak: v ^= self.tr[self.mul(ak, self.mul(fr[k][i], 1 << j) ^ self.mul(1 << i, fr[k][j]))]
                rows[i] |= v << j
        return rows
def rank_rows(rows):
    rows = list(rows); r = 0
    while rows:
        p = rows.pop()
        if p == 0: continue
        r += 1; hb = p.bit_length() - 1; rows = [x ^ p if (x >> hb) & 1 else x for x in rows]
    return r
def kernel_vectors(rows, n): return [x for x in range(1 << n) if all(bin(r & x).count("1") % 2 == 0 for r in rows)]
def gauss(n, k):
    if k > n: return 0
    num = den = 1
    for i in range(k): num *= (1 << (n - i)) - 1; den *= (1 << (i + 1)) - 1
    return num // den
def d(s, n): return s * n - s * (s + 1) // 2
F = {n: GF(n) for n in (6, 8, 10)}
# ---------- Q1
for n in (6, 8, 10):
    K = F[n]; w1 = max(n - rank_rows(K.polar((a,))) for a in range(1, K.N)); alt = all(all((r >> i) & 1 == 0 for i, r in enumerate(K.polar((a,)))) for a in random.sample(range(1, K.N), 20))
    if n == 6: w2 = max(n - rank_rows(K.polar((a, b))) for a in range(K.N) for b in range(K.N) if a or b)
    else: w2 = max(n - rank_rows(K.polar((random.randrange(K.N), random.randrange(1, K.N)))) for _ in range(3000))
    print(f"Q1: n = {n}: largest radical dimension over nonzero a: t = 1: {w1} (<= 2); t = 2: {w2} (<= 4{', exhaustive' if n == 6 else ', 3000 samples'}); polars alternating: {alt}"); assert w1 <= 2 and w2 <= 4 and alt
# ---------- Q2
ok = all(2 * (2 * d(s, n) - d(2 * s - j, n)) == 2 * (s * s + j * (n - 2 * s)) + j * (j - 1) and 2 * (j * (i - j) + (s - j) * (n - 2 * s + i) - s * (n - s) + s * s + j * (n - 2 * s)) + j * (j - 1) == 2 * s * i - j * (j + 1) for n in range(2, 30) for s in range(0, n // 2 + 1) for i in range(0, s + 1) for j in range(0, i + 1))
print("Q2:", ok); assert ok
# ---------- helpers for subspaces
def subspaces(n, s):
    if s == 1: return [(v,) for v in range(1, 1 << n)]
    out = set()
    for u in range(1, 1 << n):
        for v in range(u + 1, 1 << n): out.add(tuple(sorted((u, v, u ^ v))))
    return sorted(out)
def bil(rows, x, y):
    acc = 0
    for i in range(len(rows)):
        if (x >> i) & 1: acc ^= rows[i]
    return bin(acc & y).count("1") & 1
def cross_formula(n, s, Bc):
    """sum over (U, V) of [compatible] 2^(-d(dim(U+V))), via counting by dim(U n V)."""
    subs = subspaces(n, s); R = set(kernel_vectors(Bc, n)); total = Fr(0)
    perp = {}
    for U in subs:
        gens = U[:1] if s == 1 else U[:2]; acc = [0] * 1
        perp[U] = None
    # mask of the perp of each nonzero vector
    pm = [0] * (1 << n)
    for x in range(1, 1 << n):
        acc = 0
        for i in range(n):
            if (x >> i) & 1: acc ^= Bc[i]
        pm[x] = acc
    cnt = {}
    for U in subs:
        Uset = set(U)
        for V in subs:
            if any(bin(pm[u] & v).count("1") & 1 for u in U[:s] for v in V[:s]): continue   # generators suffice (bilinear)
            inter = Uset & set(V)
            if not inter <= R: continue
            j = len(inter).bit_length() - 1 if inter else 0; j = {0: 0, 1: 1, 3: 2}[len(inter)]
            cnt[j] = cnt.get(j, 0) + 1
    return sum(Fr(c, 2 ** d(2 * s - j, n)) for j, c in cnt.items())
# ---------- Q3
n = 6; K = F[n]; alt_index = [(i, j) for i in range(n) for j in range(i + 1, n)]
def all_alternating():
    for bits in range(1 << len(alt_index)):
        rows = [0] * n
        for k, (i, j) in enumerate(alt_index):
            if (bits >> k) & 1: rows[i] |= 1 << j; rows[j] |= 1 << i
        yield rows
pairs = [((3,), (5,)), ((1,), (40,)), ((7, 0), (2, 9)), ((0, 5), (0, 6))]; Bs = {a: K.polar(a) for p in pairs for a in p}; nul = {a: [] for a in Bs}
for M in all_alternating():
    for a, Ba in Bs.items(): nul[a].append(n - rank_rows([m ^ b for m, b in zip(M, Ba)]))
okq3 = True
for s in (1, 2):
    mu = Fr(gauss(n, s), 2 ** d(s, n))
    for a, b in pairs:
        Ea = Fr(sum(gauss(k, s) for k in nul[a]), 1 << 15); Eab = Fr(sum(gauss(k1, s) * gauss(k2, s) for k1, k2 in zip(nul[a], nul[b])), 1 << 15)
        Bc = [x ^ y for x, y in zip(Bs[a], Bs[b])]; form = cross_formula(n, s, Bc); okq3 &= Ea == mu and Eab == form
        print(f"Q3: n = 6, s = {s}, a = {a}, b = {b}: E X_a = {Ea} = mu: {Ea == mu}; E X_a X_b = {float(Eab):.6f} = (U,V) formula: {Eab == form}; ratio to mu^2 = {float(Eab / mu ** 2):.4f}")
assert okq3
# ---------- Q4
def post_bound(n, s, t): return 1 + sum(16 * 2.0 ** (-i * (n - s - 2 * t + i)) * sum(16 * 2.0 ** (s * i - j * (j + 1) / 2) for j in range(0, i + 1)) for i in range(1, s + 1))
print("Q4: E X_a X_b / mu^2 by the (U, V) formula (largest over the sampled pairs a != b) against the post's bound:")
for (n, s, npairs) in ((6, 1, 12), (8, 1, 8), (10, 1, 3), (6, 2, 6)):
    K = F[n]; mu = Fr(gauss(n, s), 2 ** d(s, n))
    for t in (1, 2):
        worst = Fr(0)
        for _ in range(npairs):
            a = tuple(random.randrange(K.N) for _ in range(t)); b = tuple(random.randrange(K.N) for _ in range(t))
            if a == b: continue
            Bc = [x ^ y for x, y in zip(K.polar(a), K.polar(b))]; worst = max(worst, cross_formula(n, s, Bc) / mu ** 2)
        print(f"    n = {n}, s = {s}, t = {t}: largest ratio {float(worst):.5f}; bound {post_bound(n, s, t):.4g}"); assert float(worst) <= post_bound(n, s, t) + 1e-9
# ---------- Q5
n = 6; nulls = nul[(3,)]; print("Q5: n = 6: " + "; ".join(f"P(nullity >= {k}) = {sum(1 for x in nulls if x >= k) / 32768:.5f} <= {min(1.0, 4 * 2.0 ** (-comb(k, 2))):.5f}" for k in (0, 2, 4, 6)))
assert all(sum(1 for x in nulls if x >= k) / 32768 <= 4 * 2.0 ** (-comb(k, 2)) for k in range(7))
# ---------- Q6
K = F[6]; allB = [K.polar((a,)) for a in range(K.N)]; hist = {}
for M in all_alternating():
    best = max(6 - rank_rows([m ^ b for m, b in zip(M, Ba)]) for Ba in allB); hist[best] = hist.get(best, 0) + 1
print(f"Q6: n = 6, t = 1: over all 32768 alternating M, the largest nullity of M + B_a over the 64 scalars: histogram {dict(sorted(hist.items()))} (worst case {min(hist)})")
for n in (8, 10):
    K = F[n]; c = 3; M5 = [0] * n
    for i in range(n):
        for j in range(n):
            M5[i] |= K.tr[K.mul(c, K.mul(K.frob(1 << i, 2), 1 << j) ^ K.mul(1 << i, K.frob(1 << j, 2)))] << j
    best = max(n - rank_rows([m ^ b for m, b in zip(M5, K.polar((a,)))]) for a in range(K.N)); print(f"    n = {n}: M = polar of Tr(c X^5): largest nullity of M + B_a over all scalars a = {best} (<= 2t + 2 = 4)"); assert best <= 4
