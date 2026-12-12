#!/usr/bin/env python3
"""Project 208 (post 20349139): exact checks on small sets W of height >= 4 and >= 5 (GF(2) linear algebra).

For each W (XORs of random flats of dimension h, and supports of random polynomials of degree <= R - h):
 K1  height: every monomial of degree < h sums to 0 on W; |W| >= 2^h; r_W >= h + 1.
 K2  H_2(W) >= 2 r_W + 1 (height 4), >= 2 r_W + 4 (height 5).
 K3  the split at a minimum-weight nonzero affine word: r_A = r_W - 1; H_2(W) >= H_2(A) + r_B.
 K4  blocks of V_A^2 (from its stabiliser): each block has dim V_i^2 >= 2 r_i - 1; a block with zero third moment has
     dim V_i^2 >= 2 r_i + 1; nonzero third moments have flattening rank >= 3; H_2(A) >= 2 r_A + 2d - s;
     the pivot-block bound rank(T_A) >= 3s - 4d.
 K5  rank(T_A) = rank(T_B) and r_B >= 1 + rank(T_B); r_B >= 4.
 K6  height 5: H_j + H_(4-j) <= N; #(weight <= j) <= H_j; sum p^|x| <= 1 + (r-1)(p + p^4) + (N/2 - r)(p^2 + p^3) + p^5 <= N ((1+p)/2)^5.
Also a direct test of the pivot argument on random block systems (K7)."""
import itertools, random
random.seed(208)

def rank(vs):
    basis = {}
    r = 0
    for v in vs:
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; r += 1; break
    return r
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
def products(basis):
    return [a & b for i, a in enumerate(basis) for b in basis[i:]]
def Hj(pts, R, j):
    n = len(pts); vs = []
    for sz in range(j + 1):
        for S in itertools.combinations(range(R), sz):
            m = sum(1 << c for c in S); vs.append(sum(1 << i for i, p in enumerate(pts) if p & m == m))
    return rank(vs)
def restrict(word, idxs): return sum(((word >> i) & 1) << k for k, i in enumerate(idxs))
def flat_rank(basis):
    rows = []
    for a in basis:
        v = 0; pos = 0
        for i, b in enumerate(basis):
            for c in basis[i + 1:]:
                v |= par(a & b & c) << pos; pos += 1
        rows.append(v)
    return rank(rows)
def third_zero(basis): return all(par(a & b & c) == 0 for a in basis for b in basis for c in basis)
def blocks_of(code_basis, n):
    """Blocks of the stabiliser of the code (coordinates 0..n-1): x in St iff x*c in C for every basis word c."""
    # parity checks of C
    C = span_basis(code_basis); k = len(C)
    # reduce to find dual: brute force via solving; n <= 64 here
    rows = [[(c >> i) & 1 for i in range(n)] for c in C]
    # gaussian elimination to RREF
    piv = []; M = [r[:] for r in rows]; rr = 0
    for col in range(n):
        p_ = next((i for i in range(rr, len(M)) if M[i][col]), None)
        if p_ is None: continue
        M[rr], M[p_] = M[p_], M[rr]
        for i in range(len(M)):
            if i != rr and M[i][col]: M[i] = [x ^ y for x, y in zip(M[i], M[rr])]
        piv.append(col); rr += 1
    free = [c for c in range(n) if c not in piv]; checks = []
    for fcol in free:
        h = [0] * n; h[fcol] = 1
        for ri, pc in enumerate(piv):
            if M[ri][fcol]: h[pc] = 1
        checks.append(sum(b << i for i, b in enumerate(h)))
    # x in St iff for all checks h and basis c: <h, x*c> = 0, i.e. <h & c, x> = 0
    eqs = span_basis([h & c for h in checks for c in C])
    # two coordinates are in the same block iff every x in the null space of eqs agrees on them
    # null space: x with par(x & e) = 0 for all e.  Compute it by elimination.
    E = [[(e >> i) & 1 for i in range(n)] for e in eqs]; piv = []; rr = 0
    for col in range(n):
        p_ = next((i for i in range(rr, len(E)) if E[i][col]), None)
        if p_ is None: continue
        E[rr], E[p_] = E[p_], E[rr]
        for i in range(len(E)):
            if i != rr and E[i][col]: E[i] = [x ^ y for x, y in zip(E[i], E[rr])]
        piv.append(col); rr += 1
    free = [c for c in range(n) if c not in piv]; null = []
    for fcol in free:
        x = [0] * n; x[fcol] = 1
        for ri, pc in enumerate(piv):
            if E[ri][fcol]: x[pc] = 1
        null.append(x)
    sig = {}
    for i in range(n): sig.setdefault(tuple(x[i] for x in null), []).append(i)
    return list(sig.values())

def random_W(R, h):
    kind = random.random()
    if kind < 0.75:
        f = {}
        for _ in range(random.randint(1, 4)):
            # random flat of dimension h: affine image of F_2^h
            while True:
                vecs = [random.randrange(1, 1 << R) for _ in range(h)]
                if rank(vecs) == h: break
            base = random.randrange(1 << R)
            for bits in range(1 << h):
                x = base
                for i in range(h):
                    if (bits >> i) & 1: x ^= vecs[i]
                f[x] = f.get(x, 0) ^ 1
        return sorted(x for x, v in f.items() if v)
    # random polynomial of degree <= R - h
    tab = [0] * (1 << R)
    for m in range(1 << R):
        if bin(m).count("1") <= R - h and random.random() < 0.5: tab[m] = 1
    for i in range(R):
        for x in range(1 << R):
            if (x >> i) & 1: tab[x] ^= tab[x ^ (1 << i)]
    return [x for x in range(1 << R) if tab[x]]

stats = {4: dict(n=0, tight=0, blocks=0, zero=0, maxd=0, piv_tight=0), 5: dict(n=0, tight=0)}
for trial in range(700):
    h = random.choice((4, 4, 5)); R = random.choice((6, 7, 8) if h == 4 else (7, 8, 9))
    W = random_W(R, h)
    if not W or len(W) > 160: continue
    N = len(W)
    # K1
    for sz in range(h):
        for S in itertools.combinations(range(R), sz):
            m = sum(1 << c for c in S); assert sum(1 for p in W if p & m == m) % 2 == 0
    VW = affine_words(W, R); r = len(VW); assert N >= 2 ** h and r >= h + 1
    H2 = rank(products(VW)); assert H2 >= 2 * r + (1 if h == 4 else 4)
    st = stats[h]; st["n"] += 1; st["tight"] += H2 == 2 * r + (1 if h == 4 else 4)
    # K3: minimum-weight nonzero word
    best = None
    for coeffs in range(1, 1 << r):
        w = 0
        for i in range(r):
            if (coeffs >> i) & 1: w ^= VW[i]
        if best is None or bin(w).count("1") < bin(best).count("1"): best = w
    Bidx = [i for i in range(N) if (best >> i) & 1]; Aidx = [i for i in range(N) if not (best >> i) & 1]; assert Aidx and Bidx
    VA = span_basis([restrict(w, Aidx) for w in VW]); VB = span_basis([restrict(w, Bidx) for w in VW])
    rA, rB = len(VA), len(VB); assert rA == r - 1
    H2A = rank(products(VA)); assert H2 >= H2A + rB
    if h == 4:
        assert rB >= 4
        # K4: blocks
        blks = blocks_of(products(VA), len(Aidx)); s = 0; sumr = 0; tot = 0
        for blk in blks:
            Vi = span_basis([restrict(w, blk) for w in VA]); ri = len(Vi); Vi2 = rank(products(Vi)); tot += Vi2; sumr += ri
            assert Vi2 >= 2 * ri - 1
            for sz in range(3):                                   # the block has height >= 3
                for bs in itertools.combinations(Vi, sz):
                    w = (1 << len(blk)) - 1
                    for b_ in bs: w &= b_
                    assert par(w) == 0
            if third_zero(Vi): assert Vi2 >= 2 * ri + 1; st["zero"] += 1
            else: s += 1; assert flat_rank(Vi) >= 3
        assert tot == H2A
        d = sumr - rA; assert d >= 0 and H2A >= 2 * rA + 2 * d - s
        rkA = flat_rank(VA); assert rkA >= 3 * s - 4 * d
        rkB = flat_rank(VB); assert rkA == rkB and rB >= 1 + rkB
        st["blocks"] += len(blks); st["maxd"] = max(st["maxd"], d); st["piv_tight"] += (rkA == 3 * s - 4 * d and s > 0)
    else:
        Hs = [Hj(W, R, j) for j in range(5)]; assert Hs[0] == 1 and Hs[1] == r and Hs[2] == H2
        assert all(Hs[j] + Hs[4 - j] <= N for j in range(5))
        wts = [bin(p).count("1") for p in W]
        assert all(sum(1 for w in wts if w <= j) <= Hs[j] for j in range(5))
        for p in (0.05, 0.2, 0.3, 0.5, 0.7, 0.9, 0.99):
            lhs = sum(p ** w for w in wts); mid = 1 + (r - 1) * (p + p ** 4) + (N / 2 - r) * (p ** 2 + p ** 3) + p ** 5; rhs = N * ((1 + p) / 2) ** 5
            assert lhs <= mid * (1 + 1e-12) and mid <= rhs * (1 + 1e-12)
for h in (4, 5):
    print(f"height {h}: {stats[h]}")
print("K1-K6 hold in every case above (heights verified directly; minimum-weight split; blocks from the stabiliser of V_A^2; third-moment ranks; weights)")

# K7: the pivot argument on random block systems: alternating trilinear forms T_i on blocks, U of codimension d
def alt_form(dim):
    coeff = {tr: random.randint(0, 1) for tr in itertools.combinations(range(dim), 3)}
    return coeff
cnt = 0; tight = 0
for trial in range(3000):
    nb = random.randint(1, 5); dims = [random.randint(3, 5) for _ in range(nb)]; forms = [alt_form(dm) if random.random() < 0.8 else {} for dm in dims]
    offs = [sum(dims[:i]) for i in range(nb)]; D = sum(dims); d = random.randint(0, min(4, D - 1))
    # U = null space of d random independent equations; basis of U as vectors in F_2^D
    while True:
        eqs = [random.randrange(1, 1 << D) for _ in range(d)]
        if rank(eqs) == d: break
    Ub = [v for v in range(1 << D) if all(par(v & e) == 0 for e in eqs)] if D <= 14 else None
    if Ub is None: continue
    Ubasis = span_basis([v for v in Ub if v])
    def Tval(x, y, z):
        tot = 0
        for i in range(nb):
            xi = (x >> offs[i]) & ((1 << dims[i]) - 1); yi = (y >> offs[i]) & ((1 << dims[i]) - 1); zi = (z >> offs[i]) & ((1 << dims[i]) - 1)
            for (a, b, c), v in forms[i].items():
                if v:
                    # alternating: determinant-like expansion of the monomial e_a^e_b^e_c
                    bits = [((w >> a) & 1, (w >> b) & 1, (w >> c) & 1) for w in (xi, yi, zi)]
                    det = 0
                    for perm in itertools.permutations(range(3)):
                        det ^= bits[0][perm[0]] & bits[1][perm[1]] & bits[2][perm[2]]
                    tot ^= det
        return tot
    def frank(basis):
        rows = []
        for a in basis:
            v = 0; pos = 0
            for i, b in enumerate(basis):
                for c in basis[i + 1:]:
                    v |= Tval(a, b, c) << pos; pos += 1
            rows.append(v)
        return rank(rows)
    s = 0
    for i in range(nb):
        if any(forms[i].values()):
            s += 1; bi = [1 << (offs[i] + j) for j in range(dims[i])]; assert frank(bi) >= 3
    rk = frank(Ubasis); assert rk >= 3 * s - 4 * d; cnt += 1; tight += (rk == 3 * s - 4 * d and 3 * s - 4 * d > 0)
print(f"K7: {cnt} random systems (1-5 blocks of dimension 3-5 with random alternating forms, a random subspace of codimension d <= 4): flattening rank on U >= 3s - 4d in all; equality with a positive bound in {tight}")
