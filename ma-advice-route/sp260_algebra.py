#!/usr/bin/env python3
"""Project 260 (self-contained): checks for Direction 2 of the Carbon review.

 B1  dim I_2(V) for V = {u : q_i(Au) = 0 for all i}, q_i = z_i + x_i*y_i, random invertible A (n = 3, 4): the space of
     polynomials of degree <= 2 vanishing on V.  (The review's Theorem 2.1 calls it n-dimensional.)
 B2  Theorem 2.1 on the input it states (a scrambled basis of span{q_i o A}): dim of the common radical, of the
     self-adjoint space {X : X^T B_k = B_k X}, of its commuting part, and idempotency.
 B3  Recovery from the true I_2(V): the self-adjoint space of all its polar forms, its rank-3 idempotents (the blocks),
     the four points of V in each block, and (L, T) with C_A(u) = 1 iff the last n coordinates of T(Lu) vanish,
     T(x, y, z) = (x, y, z + x*y); verified on all 2^(3n) inputs.
 A1  The expansion used in Theorem 2.3: for E = {h_i = 1 for all i}, E_U[(-1)^g] - E_E[(-1)^g] = -sum over nonempty S of
     (-1)^|S| E_U[(-1)^(g + h_S)], exactly, on a toy (n = 2 blocks, each the XOR of two Maj_3; 12 bits), random g.
 A2  Dimension of the space of polynomials of degree <= 2 vanishing on E for small AND-of-XOR-of-Majority shapes."""
import itertools, random
from fractions import Fraction
random.seed(260)
def nullspace(rows, ncols):
    """Basis of {v : <row, v> = 0 for all rows} over F_2; rows and vectors are ints (bit j = column j)."""
    piv = {}
    for r in rows:
        while r:
            p = r.bit_length() - 1
            if p in piv: r ^= piv[p]
            else: piv[p] = r; break
    for p in sorted(piv):                                   # reduce: clear pivot columns from the other rows
        for q in piv:
            if q != p and (piv[q] >> p) & 1: piv[q] ^= piv[p]
    out = []
    for f in range(ncols):
        if f in piv: continue
        v = 1 << f
        for p, r in piv.items():
            if (r >> f) & 1: v |= 1 << p
        out.append(v)
    return out
def rank(rows):
    piv = {}; 
    for r in rows:
        while r:
            p = r.bit_length() - 1
            if p in piv: r ^= piv[p]
            else: piv[p] = r; break
    return len(piv)
def rand_inv(N):
    while True:
        M = [random.getrandbits(N) for _ in range(N)]
        if rank(M) == N: return M
def apply(M, u): return sum(((bin(M[i] & u).count("1")) & 1) << i for i in range(len(M)))     # (Mu)_i = <row i, u>
def inverse(M):
    N = len(M); aug = [M[i] | (1 << (N + i)) for i in range(N)]
    for c in range(N):
        p = next(i for i in range(c, N) if (aug[i] >> c) & 1); aug[c], aug[p] = aug[p], aug[c]
        for i in range(N):
            if i != c and (aug[i] >> c) & 1: aug[i] ^= aug[c]
    return [a >> N for a in aug]
def selfadjoint(forms, N):
    """Basis of {X (N x N) : X^T M = M X for all M in forms}; forms are lists of N row-ints; X as list of row-ints."""
    eqs = []
    for M in forms:
        Mb = [[(M[a] >> b) & 1 for b in range(N)] for a in range(N)]
        for a in range(N):
            for b in range(N):
                e = 0                                       # sum_c X[c][a] M[c][b] + sum_c M[a][c] X[c][b]
                for c in range(N):
                    if Mb[c][b]: e ^= 1 << (c * N + a)
                    if Mb[a][c]: e ^= 1 << (c * N + b)
                if e: eqs.append(e)
    return [[(v >> (r * N)) & ((1 << N) - 1) for r in range(N)] for v in nullspace(eqs, N * N)]
def matmul(X, Y, N):                                        # row-int matrices
    Yc = [sum(((Y[r] >> c) & 1) << r for r in range(N)) for c in range(N)]
    return [sum(((bin(X[r] & Yc[c]).count("1")) & 1) << c for c in range(N)) for r in range(N)]
def madd(X, Y): return [a ^ b for a, b in zip(X, Y)]
for n in (3, 4):
    N = 3 * n; A = rand_inv(N)
    def C(u):
        w = apply(A, u); return all(((w >> (2 * n + i)) & 1) == (((w >> i) & 1) & ((w >> (n + i)) & 1)) for i in range(n))
    V = [u for u in range(1 << N) if C(u)]; assert len(V) == 4 ** n
    pairs = list(itertools.combinations(range(N), 2)); ncol = 1 + N + len(pairs)
    def mono(u): 
        r = 1
        for a in range(N): r |= ((u >> a) & 1) << (1 + a)
        for j, (a, b) in enumerate(pairs): r |= (((u >> a) & 1) & ((u >> b) & 1)) << (1 + N + j)
        return r
    I2 = nullspace([mono(v) for v in V], ncol)
    print(f"B1: n = {n}: dim I_2(V) = {len(I2)} (3n = {3 * n}; the review's Theorem 2.1 says n = {n})"); assert len(I2) == 3 * n
    def polar(f):
        M = [0] * N
        for j, (a, b) in enumerate(pairs):
            if (f >> (1 + N + j)) & 1: M[a] |= 1 << b; M[b] |= 1 << a
        return M
    # ---- B2: the stated input, a scrambled basis of span{q_i o A}
    qs = []
    for i in range(n):                                      # q_i(Au) as a coefficient vector: interpolate on all points is costly; build from A rows
        rx, ry, rz = A[i], A[n + i], A[2 * n + i]; f = 0
        for a in range(N):
            lin = ((rz >> a) & 1) ^ (((rx >> a) & 1) & ((ry >> a) & 1))
            if lin: f ^= 1 << (1 + a)
        for j, (a, b) in enumerate(pairs):
            if ((((rx >> a) & 1) & ((ry >> b) & 1)) ^ (((rx >> b) & 1) & ((ry >> a) & 1))): f ^= 1 << (1 + N + j)
        qs.append(f)
    S = rand_inv(n); ps = [0] * n
    for k in range(n):
        for i in range(n):
            if (S[k] >> i) & 1: ps[k] ^= qs[i]
    assert all(all(bin(p & mono(v)).count("1") % 2 == 0 for v in V[:200]) for p in ps)
    Ms = [polar(p) for p in ps]; rad = nullspace([r for M in Ms for r in M], N)
    comp = []; cur = list(rad)
    for a in range(N):
        if rank(cur + [1 << a]) > len(cur): cur.append(1 << a); comp.append(1 << a)
    m2 = len(comp)
    def restrict(M): return [sum(((bin(apply(M, comp[b]) & comp[a]).count("1")) & 1) << b for b in range(m2)) for a in range(m2)]
    Bs = [restrict(M) for M in Ms]; SA = selfadjoint(Bs, m2)
    eqs = []                                                # Z = sum t_j SA_j commuting with every SA_i
    for Xi in SA:
        com = [madd(matmul(Sj, Xi, m2), matmul(Xi, Sj, m2)) for Sj in SA]
        for r in range(m2):
            for c in range(m2):
                e = sum(((com[j][r] >> c) & 1) << j for j in range(len(SA)))
                if e: eqs.append(e)
    Zc = nullspace(eqs, len(SA)); Zs = []
    for v in Zc:
        Z = [0] * m2
        for j in range(len(SA)):
            if (v >> j) & 1: Z = madd(Z, SA[j])
        Zs.append(Z)
    print(f"B2: n = {n}: stated input: radical dim {len(rad)} (n), self-adjoint space dim {len(SA)} (3n = {3 * n}), commuting part dim {len(Zs)} (n), all idempotent: {all(matmul(Z, Z, m2) == Z for Z in Zs)}")
    assert len(rad) == n and len(SA) == 3 * n and len(Zs) == n
    # ---- B3: recovery from the true I_2(V)
    SA3 = selfadjoint([polar(f) for f in I2], N); assert len(SA3) == n
    elems = []
    for mask in range(1, 1 << n):
        X = [0] * N
        for j in range(n):
            if (mask >> j) & 1: X = madd(X, SA3[j])
        assert matmul(X, X, N) == X; elems.append(X)
    blocks = [X for X in elems if rank(X) == 3]; assert len(blocks) == n
    cols = {"x": [], "y": [], "z": []}
    for X in blocks:
        img = set(apply(X, u) for u in range(1 << N)) if N <= 9 else set()
        if not img:                                         # column space from the images of unit vectors
            gens = [apply(X, 1 << a) for a in range(N)]; img = {0}
            for g in gens: img |= {v ^ g for v in img}
        assert len(img) == 8
        pts = [v for v in img if v and all(bin(f & mono(v)).count("1") % 2 == 0 for f in I2)]; assert len(pts) == 3 and rank(pts) == 3
        a, b, c = pts; cols["x"].append(a); cols["y"].append(b); cols["z"].append(a ^ b ^ c)
    Bm = cols["x"] + cols["y"] + cols["z"]                   # u = sum coord_j * Bm[j]; L = inverse of the column matrix
    colmat = [sum(((Bm[j] >> r) & 1) << j for j in range(N)) for r in range(N)]; L = inverse(colmat)
    ok = True
    for u in range(1 << N):
        w = apply(L, u); last = [((w >> (2 * n + i)) & 1) ^ (((w >> i) & 1) & ((w >> (n + i)) & 1)) for i in range(n)]
        if (not any(last)) != C(u): ok = False; break
    print(f"B3: n = {n}: from the true I_2(V): self-adjoint space dim {len(SA3)} (n), {len(blocks)} rank-3 idempotents; recovered (L, T) agrees with C_A on all 2^{N} inputs: {ok}"); assert ok
# ---------- A1, A2
def maj(bits): return int(sum(bits) * 2 > len(bits))
def hvals(R, shape):
    n, k, l = shape; out = []
    for u in range(1 << R):
        b = [(u >> a) & 1 for a in range(R)]
        out.append(tuple(sum(maj(b[(i * k + j) * l:(i * k + j + 1) * l]) for j in range(k)) & 1 for i in range(n)))
    return out
shape = (2, 2, 3); R = 12; H = hvals(R, shape); pairs = list(itertools.combinations(range(R), 2)); worst = Fraction(0)
for trial in range(20):
    lin = random.getrandbits(R); quad = [p for p in pairs if random.random() < 0.3]
    g = [(bin(u & lin).count("1") + sum(((u >> a) & 1) & ((u >> b) & 1) for a, b in quad)) & 1 for u in range(1 << R)]
    EU = Fraction(sum(1 - 2 * x for x in g), 1 << R); E = [u for u in range(1 << R) if H[u] == (1, 1)]; EE = Fraction(sum(1 - 2 * g[u] for u in E), len(E)); rhs = Fraction(0)
    for S in ((0,), (1,), (0, 1)):
        rhs -= (-1) ** len(S) * Fraction(sum(1 - 2 * ((g[u] + sum(H[u][i] for i in S)) & 1) for u in range(1 << R)), 1 << R)
    worst = max(worst, abs(EU - EE - rhs))
print(f"A1: expansion identity on 20 random quadratics g, 12 bits: largest deviation {worst} (exact arithmetic); |E|/2^R = {Fraction(len(E), 1 << R)}"); assert worst == 0
for shape, R in (((2, 2, 3), 12), ((2, 1, 3), 6), ((1, 2, 5), 10), ((2, 1, 5), 10), ((1, 3, 5), 15), ((3, 1, 5), 15)):
    H = hvals(R, shape); pairs = list(itertools.combinations(range(R), 2)); rows = set()
    for u in range(1 << R):
        if all(H[u]):
            r = 1
            for a in range(R): r |= ((u >> a) & 1) << (1 + a)
            for j, (a, b) in enumerate(pairs): r |= (((u >> a) & 1) & ((u >> b) & 1)) << (1 + R + j)
            rows.add(r)
    print(f"A2: AND_{shape[0]} of XOR_{shape[1]} of Maj_{shape[2]} ({R} bits): polynomials of degree <= 2 vanishing on E: dimension {len(nullspace(list(rows), 1 + R + len(pairs)))}", flush=True)
for n in (1, 2, 5, 50): assert (8 * n) ** 2 * 4 < 256 * n * n + 1
print("A3: 4d/sqrt(l) < 1/2 for d = 2n, l = 256 n^2 + 1: checked for n = 1, 2, 5, 50 (it is 64n^2 * 4 < 256n^2 + 1)")
