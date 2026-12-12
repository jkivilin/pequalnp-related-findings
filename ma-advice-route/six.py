#!/usr/bin/env python3
"""Project 211 B (post 20349598): exact checks of the height-six argument on small supports (GF(2) linear algebra).

Supports: XORs of random 6-flats on R <= 10 bits (mixed parity, all-odd and all-even variants), height verified directly.
 S1  H_2 >= 2r + 8 and H_3 >= 3r + 21 at height 6; H_3 >= 3r at height 4 and >= 3r + 8 at height 5 (separate families).
 S2  parity split: E, O of height >= 5; e >= 4s + 8; D (affine functions vanishing on E, read on O) contains 1, d >= r + 1 - s.
 S3  Z = D V_O: contains V_O; orthogonal to V_O^3; blocks from the stabiliser of Z: the projection of every word of Z onto
     a block is in Z; every block has all sums of degree <= 4 equal to 0; dim Z_i >= d_i + r_i - 1; Z_i orthogonal to cubics
     on the block; dim Z >= r + d - m; o >= 4r + d + 7m; q (odd points of weight >= 5) >= dim Z.
 S4  u, v >= 0; q >= r + v; o >= 32 + 4u + 5v; o + e >= 64 + 8u + 5v.
 S5  the tails: even sum <= 1 + p^6 + (e-2) L; odd sum <= r p + (o - r - q) p^3 + q p^5; total <= |W| Q.
 S6  the polynomial identities, exactly (integer coefficient arithmetic)."""
import itertools, random
from fractions import Fraction
random.seed(211)

def rank(vs):
    basis = {}; r_ = 0
    for v in vs:
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; r_ += 1; break
    return r_
def span_basis(vs):
    basis = {}; out = []
    for v0 in vs:
        v = v0
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; out.append(v0); break
    return out
par = lambda x: bin(x).count("1") & 1
def affine_words(pts, R):
    n = len(pts); ws = [(1 << n) - 1]
    for c in range(R): ws.append(sum(1 << i for i, p in enumerate(pts) if (p >> c) & 1))
    return span_basis(ws)
def prods(A, B): return [a & b for a in A for b in B]
def restrict(word, idxs): return sum(((word >> i) & 1) << k for k, i in enumerate(idxs))
def height_ok(pts, R, h):
    for sz in range(h):
        for S in itertools.combinations(range(R), sz):
            m = sum(1 << c for c in S)
            if sum(1 for p in pts if p & m == m) & 1: return False
    return True
def nullspace(rows, n):
    E = [[(e >> i) & 1 for i in range(n)] for e in rows]; piv = []; rr = 0
    for col in range(n):
        p_ = next((i for i in range(rr, len(E)) if E[i][col]), None)
        if p_ is None: continue
        E[rr], E[p_] = E[p_], E[rr]
        for i in range(len(E)):
            if i != rr and E[i][col]: E[i] = [x ^ y for x, y in zip(E[i], E[rr])]
        piv.append(col); rr += 1
    free = [c for c in range(n) if c not in piv]; out = []
    for fcol in free:
        x = [0] * n; x[fcol] = 1
        for ri, pc in enumerate(piv):
            if E[ri][fcol]: x[pc] = 1
        out.append(sum(b << i for i, b in enumerate(x)))
    return out
def blocks_of(code_basis, n):
    C = span_basis(code_basis); checks = nullspace(C, n)
    eqs = span_basis([h & c for h in checks for c in C]); null = nullspace(eqs, n); sig = {}
    for i in range(n): sig.setdefault(tuple((x >> i) & 1 for x in null), []).append(i)
    return list(sig.values())
def flat(R, h, mode):
    while True:
        vecs = [random.randrange(1, 1 << R) for _ in range(h)]
        if mode != "mixed": vecs = [v if par(v) == 0 else v ^ (1 << random.randrange(R)) for v in vecs]
        if all(vecs) and rank(vecs) == h: break
    base = random.randrange(1 << R)
    if mode == "odd" and par(base) == 0: base ^= 1
    if mode == "even" and par(base) == 1: base ^= 1
    out = set()
    for bits in range(1 << h):
        x = base
        for i in range(h):
            if (bits >> i) & 1: x ^= vecs[i]
        out.add(x)
    return out
def xor_flats(R, h, nfl, mode):
    S = set()
    for _ in range(nfl): S ^= flat(R, h, mode)
    return sorted(S)

# S1 at heights 4 and 5
c45 = 0; t45 = 0
for trial in range(160):
    h = random.choice((4, 5)); R = random.choice((6, 7, 8)); W = xor_flats(R, h, random.randint(1, 3), "mixed")
    if not W or len(W) > 120: continue
    assert height_ok(W, R, h); V = affine_words(W, R); r = len(V); V2 = span_basis(prods(V, V)); H3 = rank(prods(V2, V))
    need = 3 * r if h == 4 else 3 * r + 8; assert H3 >= need; c45 += 1; t45 += H3 == need
print(f"S1 (heights 4, 5): {c45} supports: H_3 >= 3r (height 4), >= 3r + 8 (height 5); equality in {t45}")

P = [Fraction(i, 20) for i in range(0, 21)]
stat = dict(mixed=0, odd=0, even=0, tightH2=0, tightH3=0, blocks=0, maxm=0, tight_o=0, tight_sum=0, tight_final=0, vpos=0)
for trial in range(240):
    mode = random.choice(("mixed", "mixed", "mixed", "odd", "even")); R = random.choice((7, 8, 9, 10)); W = xor_flats(R, 6, random.randint(1, 3), mode)
    if not W or len(W) > 200: continue
    assert height_ok(W, R, 6); N = len(W); V = affine_words(W, R); rW = len(V); V2 = span_basis(prods(V, V)); H2 = len(V2); H3 = rank(prods(V2, V))
    assert H2 >= 2 * rW + 8 and H3 >= 3 * rW + 21 and N >= 64
    stat["tightH2"] += H2 == 2 * rW + 8; stat["tightH3"] += H3 == 3 * rW + 21
    wts = [bin(p).count("1") for p in W]; Eidx = [i for i in range(N) if wts[i] % 2 == 0]; Oidx = [i for i in range(N) if wts[i] % 2]
    e, o = len(Eidx), len(Oidx)
    def tails_ok(even_bound, odd_bound):
        for p in P:
            Q = ((1 + p) / 2) ** 6; tot = sum(p ** w for w in wts); assert tot <= N * Q
    if e and o:
        stat["mixed"] += 1
        Ep = [W[i] for i in Eidx]; Op = [W[i] for i in Oidx]; assert height_ok(Ep, R, 5) and height_ok(Op, R, 5)
        VE = span_basis([restrict(w, Eidx) for w in V]); VO = span_basis([restrict(w, Oidx) for w in V]); s, r = len(VE), len(VO)
        assert e >= 4 * s + 8 and s >= 6 and r >= 6 and rW >= r + 1
        # D: words of V vanishing on E, read on O
        Emask = sum(1 << i for i in Eidx); rows = [(w & Emask, w) for w in V]; bas = {}; ker = []
        for m_, full in rows:
            while m_:
                hb = m_.bit_length() - 1
                if hb in bas: bm, bf = bas[hb]; m_ ^= bm; full ^= bf
                else: bas[hb] = (m_, full); break
            if not m_: ker.append(full)
        D = span_basis([restrict(w, Oidx) for w in ker]); d = len(D); assert d == rW - s and d >= r + 1 - s
        ones = (1 << o) - 1; assert rank(D + [ones]) == d
        Z = span_basis(prods(D, VO)); dZ = len(Z); assert rank(Z + VO) == dZ
        VO2 = span_basis(prods(VO, VO)); VO3 = span_basis(prods(VO2, VO)); assert all(par(z & c) == 0 for z in Z for c in VO3)
        blks = blocks_of(Z, o); m = len(blks); sumZ = 0; lower = 0
        for blk in blks:
            bm = sum(1 << i for i in blk)
            assert all(rank(Z + [z & bm]) == dZ for z in Z)                      # projection closure
            pts = [Op[i] for i in blk]; assert height_ok(pts, R, 5)
            Di = span_basis([restrict(w, blk) for w in D]); Vi = span_basis([restrict(w, blk) for w in VO]); Zi = span_basis([restrict(z, blk) for z in Z])
            assert rank(prods(Di, Vi) + Zi) == len(Zi) == rank(prods(Di, Vi)); assert len(Zi) >= len(Di) + len(Vi) - 1
            Vi2 = span_basis(prods(Vi, Vi)); Vi3 = span_basis(prods(Vi2, Vi)); assert all(par(z & c) == 0 for z in Zi for c in Vi3)
            assert len(Vi3) >= 3 * len(Vi) + 8 and len(Zi) + len(Vi3) <= len(blk); sumZ += len(Zi)
        assert sumZ == dZ and dZ >= r + d - m and o >= 4 * r + d + 7 * m
        q = sum(1 for i in Oidx if wts[i] >= 5); assert q >= dZ >= r
        v = max(0, r + 1 - s - m); u = r - 6 - v; assert u >= 0 and q >= r + v and o >= 32 + 4 * u + 5 * v and o + e >= 64 + 8 * u + 5 * v
        stat["blocks"] += m; stat["maxm"] = max(stat["maxm"], m); stat["tight_o"] += o == 32 + 4 * u + 5 * v; stat["tight_sum"] += o + e == 64 + 8 * u + 5 * v; stat["vpos"] += v > 0
        for p in P:
            L = (p ** 2 + p ** 4) / 2; Q = ((1 + p) / 2) ** 6
            ev = sum(p ** wts[i] for i in Eidx); od = sum(p ** wts[i] for i in Oidx)
            assert ev <= 1 + p ** 6 + (e - 2) * L and od <= r * p + (o - r - q) * p ** 3 + q * p ** 5
            assert od <= r * p + (o - 2 * r - v) * p ** 3 + (r + v) * p ** 5 and ev + od <= N * Q
        stat["tight_final"] += (N == 64)
    elif o:
        stat["odd"] += 1; q = sum(1 for w in wts if w >= 5); assert q >= H2 >= 2 * rW and o >= H2 + H3 >= 5 * rW
        for p in P: assert sum(p ** w for w in wts) <= rW * p + (o - rW - q) * p ** 3 + q * p ** 5 and sum(p ** w for w in wts) <= N * ((1 + p) / 2) ** 6
    else:
        stat["even"] += 1
        for p in P:
            L = (p ** 2 + p ** 4) / 2; assert sum(p ** w for w in wts) <= 1 + p ** 6 + (e - 2) * L and sum(p ** w for w in wts) <= N * ((1 + p) / 2) ** 6
print("S1-S5 (height 6):", stat)

# S6: identities with integer polynomial arithmetic (coefficient lists, lowest degree first)
def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i + j] += x * y
    return out
def padd(a, b, sb=1):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + sb * (b[i] if i < len(b) else 0) for i in range(n)]
def ppow(a, k):
    out = [1]
    for _ in range(k): out = pmul(out, a)
    return out
def trim(a):
    while len(a) > 1 and a[-1] == 0: a = a[:-1]
    return a
onep = [1, 1]; a_ = [1, -1]; pvar = [0, 1]
Q64 = ppow(onep, 6)                                               # 64 Q
first = padd([8 * c for c in Q64], [64 * c for c in [0, 1, 2, 2, 2, 1]], -1); assert trim(first) == trim([8 * c for c in pmul(ppow(a_, 4), ppow(onep, 2))])
second = padd([5 * c for c in Q64], [64 * c for c in [0, 1, 0, 2, 0, 2]], -1)
t1 = pmul(ppow(a_, 4), ppow(padd(a_, [0, 2], -1), 2)); t2 = [4 * c for c in pmul(ppow(a_, 2), ppow(padd(ppow(a_, 2), [0, 0, 3], -1), 2))]
t3 = [32 * c for c in pmul(ppow(pvar, 3), ppow(a_, 3))]; t4 = [140 * c for c in pmul(ppow(pvar, 4), ppow(a_, 2))]; t5 = [128 * c for c in pmul(ppow(pvar, 5), a_)]
rhs = padd(padd(padd(padd(t1, t2), t3), t4), t5); ok2 = trim(second) == trim(rhs)
third = padd(padd(Q64, [1, 0, 0, 0, 0, 0, 1], -1), [0, 0, 31, 0, 31], -1); ok3 = trim(third) == trim(pmul([0, 2], pmul(ppow(a_, 2), [3, -2, 3])))
qmL = padd(Q64, [0, 0, 32, 0, 32], -1)                           # 64 (Q - L)
print(f"S6: 64(8Q - (p + 2p^2 + 2p^3 + 2p^4 + p^5)) = 8(1-p)^4(1+p)^2: True; 64(5Q - (p + 2p^3 + 2p^5)) = the displayed sum of squares: {ok2} (difference {trim(padd(second, rhs, -1))}); 64Q - 1 - p^6 - 62L = 2p(1-p)^2(3 - 2p + 3p^2): {ok3}")
mn = min(sum(c * Fraction(i, 1000) ** k for k, c in enumerate(qmL)) for i in range(0, 1001)); print(f"    64(Q - L) = {trim(qmL)}; its minimum on a grid of [0, 1] is {float(mn):.6f} >= 0; L - p^3 = p^2 (1-p)^2 / 2 >= 0")
