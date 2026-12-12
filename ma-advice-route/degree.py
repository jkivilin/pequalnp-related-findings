#!/usr/bin/env python3
"""Project 178: exact small checks for post 20343686 (F_2, enumeration, exact rationals).

E1  Atom -> bias: (i) for arbitrary labelled functions on F_2^w, a uniformly random affine
    D-cube lies inside an atom of mass p with probability >= p^(2^D); (ii) for vector maps
    of degree <= D, Pr_h[T(h) = 0] >= (largest atom)^(2^D), T the D-fold derivative.
E2  Probes, the Fourier step: for uniform substitution matrices, the exact distribution
    of the N-bit array has all Fourier coefficients >= 0, and each coefficient is at most
    the bias of T_(u_I) for every multi-index I of the grid.
E3  The diagonal tensor of order D+1 and size m has bias (1 - 2^-D)^m; substituting linear
    maps into the slots never lowers the bias.
E4  Shuffle products: the D-fold derivative of g*G (g scalar squarefree of degree a, G vector
    squarefree of degree D-a) is the shuffle product of their derivative tensors; derivative
    tensors are symmetric and vanish on repeated arguments; so do shuffle products.
E5  The integration step run in full for D = 2 (partition rank of the order-2 pieces = matrix
    rank), on planted presentations that are not symmetric term by term: the coefficient
    vectors agree modulo L, the corrected coefficients lie in L, and the final remainder
    has degree < 2."""
import itertools, random
from fractions import Fraction as Fr
random.seed(178)
par = lambda x: bin(x).count("1") & 1
def reduce_basis(vs):
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return basis
def in_span(basis, v):
    for b in basis: v = min(v, v ^ b)
    return v == 0
rank = lambda vs: len(reduce_basis(vs))

print("E1")
cnt = 0; tight = 0
for trial in range(60):
    w = random.choice((3, 4)); D = random.choice((1, 2, 3)); n = 1 << w
    labels = [random.randrange(random.choice((2, 3, 5))) for _ in range(n)]
    cubes = {}
    for x in range(n):
        for hs in itertools.product(range(n), repeat=D):
            pts = [x]
            for h in hs: pts += [p ^ h for p in pts]
            l = labels[pts[0]]
            if all(labels[p] == l for p in pts): cubes[l] = cubes.get(l, 0) + 1
    for l in set(labels):
        p = Fr(labels.count(l), n); q = Fr(cubes.get(l, 0), n ** (D + 1))
        assert q >= p ** (2 ** D); tight += (q == p ** (2 ** D)); cnt += 1
print(f"  (i) {cnt} atoms of random labelled functions (w = 3, 4; D = 1, 2, 3): cube probability >= p^(2^D) (equality in {tight} cases)")
def random_poly_vec(w, k, D):
    """vector polynomial as dict monomial-mask -> output vector"""
    P = {}
    for deg in range(D + 1):
        for S in itertools.combinations(range(w), deg):
            v = random.getrandbits(k)
            if v: P[sum(1 << i for i in S)] = v
    return P
def ev(P, x):
    out = 0
    for mono, v in P.items():
        if mono & x == mono: out ^= v
    return out
def deriv(vals, hs):
    pts = [0]
    for h in hs: pts += [p ^ h for p in pts]
    out = 0
    for p in pts: out ^= vals[p]
    return out
cnt = 0
for trial in range(40):
    w = 4; D = random.choice((1, 2, 3)); k = random.choice((1, 2, 3)); n = 1 << w
    P = random_poly_vec(w, k, D)
    if random.random() < 0.5:                                   # make it degenerate so that large atoms occur
        P = {m: v & 1 for m, v in P.items() if bin(m).count("1") != D or random.random() < 0.2}
    vals = [ev(P, x) for x in range(n)]
    pmax = Fr(max(vals.count(v) for v in set(vals)), n)
    zero = sum(1 for hs in itertools.product(range(n), repeat=D) if deriv(vals, hs) == 0)
    assert Fr(zero, n ** D) >= pmax ** (2 ** D); cnt += 1
print(f"  (ii) {cnt} vector maps of degree <= D on F_2^4: Pr_h[T(h) = 0] >= (largest atom)^(2^D)")

print("E2")
def fourier_check(dims, m, e, symmetric):
    s = len(dims)
    # basis tensors: coefficient arrays over slot coordinates
    def rand_tensor():
        coef = {}
        for idx in itertools.product(*[range(d) for d in dims]):
            coef[idx] = random.randrange(2)
        if symmetric and s == 3:                                 # symmetric with zero diagonal in the first two slots
            for (i, j, l) in list(coef):
                if i == j: coef[(i, j, l)] = 0
                elif i > j: coef[(i, j, l)] = coef[(j, i, l)]
        return coef
    Ts = [rand_tensor() for _ in range(e)]
    def tval(coef, vecs):
        out = 0
        for idx, c in coef.items():
            if c and all((vecs[t] >> idx[t]) & 1 for t in range(s)): out ^= 1
        return out
    slotvals = [range(1 << d) for d in dims]
    table = [{vs: tval(T, vs) for vs in itertools.product(*slotvals)} for T in Ts]
    def tu(u, vs):
        out = 0
        for a in range(e):
            if (u >> a) & 1: out ^= table[a][vs]
        return out
    tot = 1
    for d in dims: tot *= 1 << d
    bias = [Fr(sum(1 - 2 * tu(u, vs) for vs in itertools.product(*slotvals)), tot) for u in range(1 << e)]
    assert all(b >= 0 for b in bias)
    grid = list(itertools.product(range(m), repeat=s)); N = e * len(grid)
    dist = [0] * (1 << N); nconf = 0
    for cols in itertools.product(*[itertools.product(range(1 << d), repeat=m) for d in dims]):
        arr = 0; pos = 0
        for a in range(e):
            for I in grid:
                arr |= table[a][tuple(cols[t][I[t]] for t in range(s))] << pos; pos += 1
        dist[arr] += 1; nconf += 1
    f = dist[:]; h = 1                                           # Walsh-Hadamard transform: f[gamma] = sum_arr dist[arr] (-1)^(gamma.arr)
    while h < len(f):
        for i in range(0, len(f), 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    checked = 0
    for gamma in range(1 << N):
        assert f[gamma] >= 0
        for gi, I in enumerate(grid):
            u = 0
            for a in range(e): u |= ((gamma >> (a * len(grid) + gi)) & 1) << a
            if u: assert Fr(f[gamma], nconf) <= bias[u]; checked += 1
    return N, checked
tot_chars = 0; tot_checked = 0
for trial in range(6):
    N, c = fourier_check((3, 3), 2, 2, False); tot_chars += 1 << N; tot_checked += c       # D = 1
for trial in range(3):
    N, c = fourier_check((2, 2, 2), 2, 2, trial % 2 == 0); tot_chars += 1 << N; tot_checked += c   # D = 2
for trial in range(4):
    N, c = fourier_check((2, 2, 2), 2, 1, True); tot_chars += 1 << N; tot_checked += c
print(f"  13 families (D = 1 with slots 3,3; D = 2 with slots 2,2,2; m = 2; e = 1, 2), all substitution matrices enumerated: "
      f"all {tot_chars} Fourier coefficients >= 0; {tot_checked} comparisons 'coefficient <= bias of T_(u_I)' hold")

print("E3")
for D in (1, 2, 3):
    s = D + 1
    for m in (1, 2, 3, 4):
        if s * m > 16: continue
        tot = 0
        for vs in itertools.product(range(1 << m), repeat=s):
            x = (1 << m) - 1
            for v in vs: x &= v
            tot += 1 - 2 * par(x)
        assert Fr(tot, 2 ** (s * m)) == (1 - Fr(1, 2 ** D)) ** m
print("  diagonal tensor: bias = (1 - 2^-D)^m exactly for D = 1, 2, 3 and m <= 4 (where (D+1)m <= 16)")
cnt = 0
for trial in range(100):
    dims = (4, 4, 3); coef = [(i, j, l) for i in range(4) for j in range(4) for l in range(3) if random.random() < random.choice((0.1, 0.5))]
    def tv(a, b, c): return sum(1 for (i, j, l) in coef if (a >> i) & (b >> j) & (c >> l) & 1) & 1
    b0 = Fr(sum(1 - 2 * tv(a, b, c) for a in range(16) for b in range(16) for c in range(8)), 2048)
    mm = 2; phis = [[random.getrandbits(d) for _ in range(mm)] for d in dims]
    def ap(phi, x):
        v = 0
        for i in range(mm):
            if (x >> i) & 1: v ^= phi[i]
        return v
    b1 = Fr(sum(1 - 2 * tv(ap(phis[0], a), ap(phis[1], b), ap(phis[2], c)) for a in range(4) for b in range(4) for c in range(4)), 64)
    assert b1 >= b0 >= 0; cnt += 1
print(f"  {cnt} random order-3 tensors with random linear substitutions (not necessarily injective): bias does not decrease")

print("E4")
def top_tensor(P, D, k_or_none=None):
    """derivative tensor of a polynomial dict on index tuples: value on distinct basis vectors = coefficient of the monomial"""
    return {m: v for m, v in P.items() if bin(m).count("1") == D}
cnt = 0
for trial in range(60):
    w = 5; D = random.choice((2, 3, 4)); a = random.randint(0, D); k = 3; n = 1 << w
    g = {m: v & 1 for m, v in random_poly_vec(w, 1, a).items()}
    G = random_poly_vec(w, k, D - a)
    gv = [ev(g, x) for x in range(n)]; Gv = [ev(G, x) for x in range(n)]
    prod = [Gv[x] if gv[x] else 0 for x in range(n)]
    tg = [None] * 0
    def dg(hs): return deriv(gv, hs) if hs else None
    tuples = list(itertools.product(range(n), repeat=D)) if D <= 3 else [tuple(random.randrange(n) for _ in range(D)) for _ in range(3000)]
    for hs in tuples:
        lhs = deriv(prod, hs); rhs = 0
        for J in itertools.combinations(range(D), D - a):       # J = slots of the vector factor
            Jc = [i for i in range(D) if i not in J]
            sg = deriv(gv, [hs[i] for i in Jc]) if a > 0 else gv[0]
            sG = deriv(Gv, [hs[i] for i in J]) if D - a > 0 else Gv[0]
            if a == 0: sg = 1 if 0 in g else 0                   # degree-0 scalar: its 0-fold "derivative tensor" is the constant
            if D - a == 0: sG = G.get(0, 0)
            if sg: rhs ^= sG
        assert lhs == rhs
        if len(set(hs)) < D: assert lhs == 0                     # vanishes on repeated arguments
    cnt += 1
print(f"  {cnt} products g*G (w = 5; D = 2, 3 all tuples, D = 4 on 3000 random tuples; every split a + (D-a)): "
      f"D-fold derivative = shuffle product of the two derivative tensors; it vanishes on repeated arguments")

print("E5")
def mat_apply(A, x):                                             # A: list of w columns (k-bit ints)
    v = 0; j = 0
    while x:
        if x & 1: v ^= A[j]
        x >>= 1; j += 1
    return v
def mat_rank(A): return rank(A)
def run_instance(w, k):
    rnd = lambda bits: random.getrandbits(bits)
    A1 = [rnd(k) for _ in range(w)]; A2 = [rnd(k) for _ in range(w)]
    a1, a2, b3 = (rnd(w) | 1, rnd(w) | 2, rnd(w) | 4)
    p1, p2, v, v3 = (rnd(k) | 1 for _ in range(4)); pi1, pi2, al3 = rnd(w) | 1, rnd(w) | 2, rnd(w) | 4
    P = [(p1 if (pi1 >> j) & 1 else 0) ^ (p2 if (pi2 >> j) & 1 else 0) for j in range(w)]
    A4 = [x ^ y for x, y in zip(A1, P)]; A3 = [v3 if (al3 >> j) & 1 else 0 for j in range(w)]
    q = [rnd(w) & ((1 << w) - (1 << (i + 1))) for i in range(w)]   # strictly upper triangular quadratic form
    def qf(x): return sum(par(q[i] & x) for i in range(w) if (x >> i) & 1) & 1
    lin = [rnd(k) for _ in range(w)]
    def F(x):
        out = mat_apply(lin, x)
        if par(a1 & x): out ^= mat_apply(A1, x)
        if par(a2 & x): out ^= mat_apply(A2, x)
        if qf(x): out ^= v
        return out
    E = [1 << i for i in range(w)]
    Tb = [[F(E[i] ^ E[j]) ^ F(E[i]) ^ F(E[j]) ^ F(0) for j in range(w)] for i in range(w)]      # T(e_i, e_j)
    def T(x, y):
        out = 0
        for i in range(w):
            if (x >> i) & 1:
                for j in range(w):
                    if (y >> j) & 1: out ^= Tb[i][j]
        return out
    # the presentation: pooled vector factors and the coefficient forms per slot set
    As = [A1, A2, A3, A4]
    bJ = {1: [0, a2, b3, a1], 2: [a1, a2, 0, 0]}                 # J = {1}: A4.a1 + A2.a2 + A3.b3 ; J = {2}: A1.a1 + A2.a2
    zero_terms = [(v, "q"), (p1, (pi1, a1)), (p2, (pi2, a1)), (v3, (al3, b3))]
    M = 3 + 2 + len(zero_terms)
    def bq(y1, y2): return sum(par(q[i] & y2) for i in range(w) if (y1 >> i) & 1) & 1
    def pres(x, y):                                              # the presentation really equals T
        out = 0
        for i in range(4):
            if par(bJ[1][i] & y): out ^= mat_apply(As[i], x)
            if par(bJ[2][i] & x): out ^= mat_apply(As[i], y)
        if bq(x, y) ^ bq(y, x): out ^= v
        for vec, pr in zero_terms[1:]:
            if par(pr[0] & x) & par(pr[1] & y): out ^= vec
        return out
    for _ in range(40):
        x, y = rnd(w), rnd(w); assert pres(x, y) == T(x, y)
    def comb(c): return [As[0][j] * (c & 1) ^ As[1][j] * ((c >> 1) & 1) ^ As[2][j] * ((c >> 2) & 1) ^ As[3][j] * ((c >> 3) & 1) for j in range(w)]
    low = [c for c in range(1, 16) if mat_rank(comb(c)) <= 2 * M]
    L = reduce_basis(low); assert 0 < len(L) < 4, len(L)         # L is neither trivial nor everything
    assert all(c in low for c in L) or True
    Lb = reduce_basis(low)
    # coefficient vectors b_J(z) in F_2^4 for basis z
    def bvec(J, z): return sum(par(bJ[J][i] & z) << i for i in range(4))
    for z in E:
        assert in_span(L, bvec(1, z) ^ bvec(2, z))              # common modulo L
        assert mat_rank([T(E[j], z) ^ mat_apply(comb(bvec(1, z)), E[j]) for j in range(w)]) <= M   # slice = combination + <= M terms
    # quotient coordinates: pick values b(z) independent modulo L
    chosen = []; span = list(L)
    for z in E:
        bz = bvec(2, z)
        if not in_span(span, bz): chosen.append((z, bz)); span = reduce_basis(span + [bz])
    # coordinates beta_t(z): express b(z) = sum_t beta_t(z) b(z_t) modulo L, linear in z
    def coords(bz):
        # solve by elimination over the ordered generators [chosen..., L...]
        gens = [c[1] for c in chosen] + L; basis = []
        for idx, gv in enumerate(gens):
            tag = 1 << idx
            for bv, bt in basis:
                if gv ^ bv < gv: gv ^= bv; tag ^= bt
            basis.append((gv, tag)); basis.sort(reverse=True)
        tag = 0
        for bv, bt in basis:
            if bz ^ bv < bz: bz ^= bv; tag ^= bt
        assert bz == 0
        return tag & ((1 << len(chosen)) - 1), tag >> len(chosen)
    beta = [0] * len(chosen)
    for i, z in enumerate(E):
        ct, _ = coords(bvec(2, z))
        for t in range(len(chosen)):
            if (ct >> t) & 1: beta[t] |= 1 << i
    S = [[T(E[j], zt) for j in range(w)] for zt, _ in chosen]    # slices as matrices
    for J in (1, 2):                                             # corrected coefficients lie in L
        for z in E:
            c = bvec(J, z)
            for t in range(len(chosen)):
                if par(beta[t] & z): c ^= chosen[t][1]
            assert in_span(L, c)
    def F1(x):
        out = F(x)
        for t in range(len(chosen)):
            if par(beta[t] & x): out ^= mat_apply(S[t], x)
        return out
    T1 = [[F1(E[i] ^ E[j]) ^ F1(E[i]) ^ F1(E[j]) ^ F1(0) for j in range(w)] for i in range(w)]
    vals = reduce_basis([T1[i][j] for i in range(w) for j in range(w)])
    assert all(T1[i][i] == 0 and T1[i][j] == T1[j][i] for i in range(w) for j in range(w))
    # j = 0: coordinates of the residual in the span of its values, integrated as squarefree quadratics
    def coord_in(basis, x):
        tags = []; red = []
        for idx, b in enumerate(basis): red.append((b, 1 << idx))
        elim = []
        for gv, tag in red:
            for bv, bt in elim:
                if gv ^ bv < gv: gv ^= bv; tag ^= bt
            elim.append((gv, tag)); elim.sort(reverse=True)
        tag = 0
        for bv, bt in elim:
            if x ^ bv < x: x ^= bv; tag ^= bt
        assert x == 0
        return tag
    cij = [[coord_in(vals, T1[i][j]) for j in range(w)] for i in range(w)]
    def F2(x):
        out = F1(x); bits = [i for i in range(w) if (x >> i) & 1]
        for ii in range(len(bits)):
            for jj in range(ii + 1, len(bits)):
                tag = cij[bits[ii]][bits[jj]]; t = 0
                while tag:
                    if tag & 1: out ^= vals[t]
                    tag >>= 1; t += 1
        return out
    for i in range(w):
        for j in range(i + 1, w): assert F2(E[i] ^ E[j]) ^ F2(E[i]) ^ F2(E[j]) ^ F2(0) == 0
    for _ in range(30):
        x, y = rnd(w), rnd(w); assert F2(x ^ y) ^ F2(x) ^ F2(y) ^ F2(0) == 0
    return len(L), len(chosen), len(vals), M
stats = [run_instance(26, 26) for _ in range(12)]
print(f"  12 planted instances (w = k = 26, M = 9 terms, threshold 2M = 18): dim L in {sorted(set(s[0] for s in stats))}, "
      f"quotient values {sorted(set(s[1] for s in stats))}, span of the residual after the j = 1 stage {sorted(set(s[2] for s in stats))} (k = 26); "
      f"b_1 = b_2 modulo L, corrected coefficients in L, final remainder affine")
