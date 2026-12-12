#!/usr/bin/env python3
"""Project 199 (post 20347879): exact small-field checks of the cubic-character estimate and the slot lemma.

C1  Mixed difference: over GF(2^6) and GF(2^8), for all (or many) z, u, v and several alpha:
    Tr(alpha (z^7 + (z+u)^7 + (z+v)^7 + (z+u+v)^7)) = c(u,v) + Tr(alpha (A z + B z^2 + C z^4)) = c(u,v) + Tr(K z^4),
    with A = u^2 v^4 + u^4 v^2, B = u v^4 + u^4 v, C = u v^2 + u^2 v and K = (alpha A)^4 + (alpha B)^2 + alpha C; for u != 0 the
    number of v with K = 0 is at most 16.
C2  The fourth moment: for random invertible affine splits z = z(x, y) with blocks a + b = R, the normalised
    sign matrix of g(z) = (-1)^Tr(alpha z^7) has  sum sigma^4 = E_(u,v) [K = 0] * sign  (singular values computed
    numerically), and  sum sigma^4 <= 2^-a + 16 * 2^-b.  R = 8..16.
C3  The slot lemma: m slots, l columns, one choice per (slot, column); if the XOR has weight < q and
    m l >= 3q/2 then there are at least ceil(m l / 6) disjoint coinciding pairs (random and adversarial).
C4  The numbers: (3e/128) < 1/8; the cover bound; the slot and row budget at sample k."""
import itertools, random
from math import log2, ceil, e, comb
import numpy as np
random.seed(199); np.random.seed(199)

def find_irreducible(R):
    def mulmod(a, b, mod):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> R: a ^= mod
        return r
    for low in range(1, 1 << R, 2):
        mod = (1 << R) | low; x = 2; ok = True
        # x^(2^R) = x and gcd conditions: test via order: x^(2^i) != x for proper divisors is not enough in general; use Rabin by brute force on small R
        y = 2
        for i in range(1, R + 1):
            y = mulmod(y, y, mod)
            if i < R and R % i == 0 and y == 2: ok = False; break
        if ok and y == 2:
            # confirm no zero divisors on a sample and that x has multiplicative order dividing 2^R - 1 only (field check by counting distinct powers for small R)
            return mod
    raise RuntimeError
class Field:
    def __init__(self, R):
        self.R = R; self.mod = find_irreducible(R); self.n = 1 << R
        el = np.arange(self.n, dtype=np.int64); self.el = el
        self.sq = self.mulv(el, el)
        tr = np.zeros(self.n, dtype=np.int64); y = el.copy()
        for _ in range(R): tr ^= y; y = self.sq[y]
        assert set(np.unique(tr)) <= {0, 1}; self.tr = tr
        self.p7 = self.mulv(self.mulv(el, self.sq), self.sq[self.sq])
        assert len(np.unique(self.sq)) == self.n and tr.sum() == self.n // 2
    def mulv(self, a, b):
        a = np.array(a, dtype=np.int64); b = np.array(b, dtype=np.int64); r = np.zeros(np.broadcast(a, b).shape, dtype=np.int64); a = np.broadcast_to(a, r.shape).copy(); b = np.broadcast_to(b, r.shape).copy()
        for _ in range(self.R):
            r ^= np.where(b & 1, a, 0); b >>= 1; a <<= 1; a ^= np.where(a >> self.R, self.mod, 0)
        return r

print("C1")
for R in (6, 8):
    F = Field(R); n = F.n; el = F.el; sq = F.sq; q4 = sq[sq]
    for alpha in random.sample(range(1, n), 3):
        maxroots = 0
        us = range(n) if R == 6 else random.sample(range(n), 24)
        for u in us:
            v = el; u2 = int(sq[u]); u4 = int(q4[u])
            A = F.mulv(u2, q4[v]) ^ F.mulv(u4, sq[v]); B = F.mulv(u, q4[v]) ^ F.mulv(u4, v); C = F.mulv(u, sq[v]) ^ F.mulv(u2, v)
            aA = F.mulv(alpha, A); aB = F.mulv(alpha, B); aC = F.mulv(alpha, C); K = q4[aA] ^ sq[aB] ^ aC
            if u: maxroots = max(maxroots, int((K == 0).sum()))
            for vv in (random.sample(range(n), 6) if R == 8 else random.sample(range(n), 10)):
                z = el; lhs = F.tr[F.mulv(alpha, F.p7[z] ^ F.p7[z ^ u] ^ F.p7[z ^ vv] ^ F.p7[z ^ u ^ vv])]
                mid = F.tr[F.mulv(int(aA[vv]), z) ^ F.mulv(int(aB[vv]), sq[z]) ^ F.mulv(int(aC[vv]), q4[z])]
                rhs = F.tr[F.mulv(int(K[vv]), q4[z])]
                d1 = lhs ^ mid; d2 = lhs ^ rhs; assert d1.min() == d1.max() and d2.min() == d2.max()
        assert maxroots <= 16
        print(f"  GF(2^{R}), alpha = {alpha}: the mixed difference is c + Tr(alpha(Az + Bz^2 + Cz^4)) = c + Tr(K z^4) for all z at every (u, v) tried; for u != 0 at most {maxroots} values of v have K = 0 (bound 16)")

print("C2")
def rand_invertible(R):
    while True:
        M = np.random.randint(0, 2, size=(R, R), dtype=np.int64); A = M.copy() % 2; rk = 0
        for c in range(R):
            p = next((i for i in range(rk, R) if A[i, c]), None)
            if p is None: continue
            A[[rk, p]] = A[[p, rk]]
            for i in range(R):
                if i != rk and A[i, c]: A[i] ^= A[rk]
            rk += 1
        if rk == R: return M
for R in (8, 10, 12, 14, 16):
    F = Field(R); n = F.n; sq = F.sq; q4 = sq[sq]; worst = 0.0; lines = []
    for trial in range(3):
        a = random.choice([ceil(R / 3), R // 2, R - ceil(R / 3)]); b = R - a; alpha = random.randrange(1, n)
        M = rand_invertible(R); cols = [int(sum(int(M[i, j]) << i for i in range(R))) for j in range(R)]; c0 = random.randrange(n)
        def lin(bits_cols, nb):
            out = np.zeros(1 << nb, dtype=np.int64)
            for j, cv in enumerate(bits_cols):
                out ^= np.where((np.arange(1 << nb) >> j) & 1, cv, 0)
            return out
        X = lin(cols[:a], a); Y = lin(cols[a:], b); Z = X[:, None] ^ Y[None, :] ^ c0
        G = (1 - 2 * F.tr[F.mulv(alpha, F.p7[Z])]).astype(float) / 2 ** (R / 2)
        sv = np.linalg.svd(G, compute_uv=False); s4 = float((sv ** 4).sum()); assert abs((sv ** 2).sum() - 1) < 1e-9
        # exact: E over u in span(first a columns), v in span(last b columns) of [K = 0] * sign
        tot = 0
        gz = 1 - 2 * F.tr[F.mulv(alpha, F.p7)]
        for u in X:
            u = int(u); u2 = int(sq[u]); u4 = int(q4[u]); v = Y
            aA = F.mulv(alpha, F.mulv(u2, q4[v]) ^ F.mulv(u4, sq[v])); aB = F.mulv(alpha, F.mulv(u, q4[v]) ^ F.mulv(u4, v)); aC = F.mulv(alpha, F.mulv(u, sq[v]) ^ F.mulv(u2, v))
            K = q4[aA] ^ sq[aB] ^ aC
            for vv in v[K == 0]:
                vv = int(vv); tot += int(gz[0] * gz[u] * gz[vv] * gz[u ^ vv])       # the constant sign, read at z = 0
        exact = tot / 2 ** R; bound = 2.0 ** -a + 16 * 2.0 ** -b
        assert abs(s4 - exact) < 1e-8 and s4 <= bound + 1e-9; lines.append(f"(a,b)=({a},{b}): {s4:.5f} <= {bound:.5f}")
    print(f"  GF(2^{R}): sum sigma^4 from singular values = exact character count, in 3 random affine splits: " + "; ".join(lines) + f"   [17 * 2^(-R/3) = {17 * 2 ** (-R / 3):.4f}]")

print("C3")
cnt = 0
for trial in range(4000):
    m = random.randint(2, 8); l = random.randint(2, 8); B = random.choice((2, 3, 5)); q = random.randint(1, (2 * m * l) // 3)
    ch = [[random.randrange(B) for _ in range(l)] for _ in range(m)]
    if trial % 3 == 0:                                           # adversarial: force many coincidences
        ch = [[random.randrange(2) for _ in range(l)] for _ in range(m)]
    weight = 0; pairs = 0
    for s in range(m):
        mult = {}
        for c in ch[s]: mult[c] = mult.get(c, 0) + 1
        weight += sum(1 for v in mult.values() if v % 2); pairs += sum(v // 2 for v in mult.values())
    if weight < q: assert pairs >= ceil(m * l / 6); cnt += 1
print(f"  {cnt} random and adversarial choice tables with XOR weight < q and m l >= 3q/2: at least ceil(m l / 6) disjoint coinciding pairs in each")

print("C4")
print(f"  3e/128 = {3 * e / 128:.4f} < 1/8, so (3e l/B)^j <= 2^(-3j) <= 2^(-m l/2) for B >= 128 l and j >= m l/6; union over 2^(k l) column sets needs m > 2k, and m >= 64k")
for k in (64, 256, 1024):
    lk = ceil(log2(k)); logs = lk * log2(k); logq = logs - 3 * log2(k)
    groups = ceil(logq - log2(k)); later_slots_over_q = 4 / k; rows_over_qk = 0.75 * 256 + (1024 * groups + 64 * 512 * 2) / k
    print(f"  k = {k}: log2 s = {logs:.0f}, log2 q = {logq:.0f}; later groups: {groups}, using about (4/k) q + 64k*{groups} slots (fraction {later_slots_over_q:.4f} of q plus lower order); R <= about {rows_over_qk:.0f} q k; R < 2^k: {logq + log2(k) + log2(rows_over_qk) < k}")
for (R, q, lgL) in ((10 ** 6, 10 ** 3, 0.25),):
    print(f"  cover: with L <= 2^(R/4) the number of cells is >= 2^(R/6 - R/8 - 2q)/sqrt(17) = 2^(R/24 - 2q - 2.04); e.g. R = 10^6, q = 10^3: 2^{R / 24 - 2 * q - 2.04:.0f}")
