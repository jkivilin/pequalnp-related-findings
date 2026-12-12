#!/usr/bin/env python3
"""Project 176: exact small checks for post 20343483 (F_2, bitmasks, enumeration).

Q1  Collision bound: for random quadratic maps F: F_2^w -> F_2^k, the collision probability
    Pr[F(r) = F(r')] is at most E_x 2^(-rank B(x, .)), and (max word probability)^2 is at most
    the collision probability.
Q2  First triangular argument, abstractly: N(c) = N_0 + sum_i c_i E_i, where E_i is supported on
    the leading block [1..i] x [1..i] and has (i, i) entry f_i.  Over all c:
    E 2^(-rank N(c)) <= (3/4)^(number of i with f_i = 1).  Random instances, t <= 9, exact.
Q3  Second triangular argument: the pick algorithm on a linear space of matrices, for
    generic and for planted jointly-low-rank spaces.  It ends with a matrix of rank > R
    (directly, or as the backward-chosen combination after 2R + 1 picks) or with (X, Z)
    such that every matrix maps X into Z, codim X <= 2R^2, dim Z <= 2R^2.  The outcome
    "compressed" is checked against all 2^dim matrices of the space.
Q4  Affine modulo V: a quadratic map restricted to L whose polar form takes values in V is
    affine modulo V on every coset of L (random instances).
Q5  The count: l <= 192 d^7 and the total dimension to avoid, against 100000 d^15."""
import itertools, random
from fractions import Fraction as Fr
random.seed(176)
def rank_rows(rows):
    basis = []
    for r in rows:
        for b in basis: r = min(r, r ^ b)
        if r: basis.append(r)
    return len(basis)
def reduce_basis(vs):
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return basis
def in_span(basis, v):
    for b in basis: v = min(v, v ^ b)
    return v == 0
par = lambda x: bin(x).count("1") & 1

print("Q1")
cnt = 0
for trial in range(200):
    w = random.randint(3, 6); k = random.randint(2, 5)
    # coordinate j: r^T Qj r + lj.r + cj with Qj upper triangular
    Q = [[random.getrandbits(w) & ((1 << w) - (1 << (i + 1))) for i in range(w)] for _ in range(k)]   # Q[j][i] = mask of i' > i
    lin = [random.getrandbits(w) for _ in range(k)]; cst = [random.randrange(2) for _ in range(k)]
    def F(r):
        out = 0
        for j in range(k):
            v = par(lin[j] & r) ^ cst[j]
            for i in range(w):
                if (r >> i) & 1: v ^= par(Q[j][i] & r)
            out |= v << j
        return out
    vals = [F(r) for r in range(1 << w)]; n = 1 << w
    hist = {}
    for v in vals: hist[v] = hist.get(v, 0) + 1
    coll = Fr(sum(c * c for c in hist.values()), n * n); pmax = Fr(max(hist.values()), n)
    tot = Fr(0)
    for x in range(n):
        cols = [vals[x ^ (1 << i)] ^ vals[x] ^ vals[1 << i] ^ vals[0] for i in range(w)]      # B(x, e_i)
        tot += Fr(1, 2 ** rank_rows(cols))
    assert pmax * pmax <= coll <= tot / n; cnt += 1
print(f"  {cnt} random quadratic maps: (largest word probability)^2 <= collision probability <= E_x 2^(-rank B(x, .))")

print("Q2")
cnt = 0; worst = 0.0
for trial in range(400):
    t = random.randint(1, 9)
    N0 = [random.getrandbits(t) for _ in range(t)]                # rows as bitmasks over columns
    f = [random.randrange(2) for _ in range(t)]; E = []
    for i in range(t):
        rows = [0] * t
        for a in range(i + 1):
            m = random.getrandbits(i + 1)
            rows[a] = m
        rows[i] = (rows[i] & ~(1 << i)) | (f[i] << i)
        if random.random() < 0.3: rows = [0] * i + [f[i] << i] + [0] * (t - i - 1)
        E.append(rows)
    tot = Fr(0)
    for c in range(1 << t):
        rows = N0[:]
        for i in range(t):
            if (c >> i) & 1: rows = [x ^ y for x, y in zip(rows, E[i])]
        tot += Fr(1, 2 ** rank_rows(rows))
    val = tot / (1 << t); bound = Fr(3, 4) ** sum(f)
    assert val <= bound; worst = max(worst, float(val / bound)); cnt += 1
print(f"  {cnt} random instances (t <= 9), all c enumerated: E 2^(-rank) <= (3/4)^w (largest ratio to the bound {worst:.3f})")

print("Q3")
def mat_apply(A, x, m):                  # A: list of m column vectors (bitmask over rows); x: bitmask over columns
    v = 0
    for j in range(m):
        if (x >> j) & 1: v ^= A[j]
    return v
def kernel(A, m, within):
    """basis of {x in span(within) : A x = 0}"""
    imgs = [(mat_apply(A, b, m), b) for b in within]; basis = []; out = []
    for img, b in imgs:
        for bi, bb in basis:
            if img ^ bi < img: img ^= bi; b ^= bb
        if img: basis.append((img, b)); basis.sort(reverse=True)
        else: out.append(b)
    return out
def pick_algorithm(As, nrows, m, R):
    X = [1 << j for j in range(m)]; Z = []; picks = []
    while True:
        cand = None
        for idx, A in enumerate(As):
            for b in X:
                if not in_span(Z, mat_apply(A, b, m)): cand = (idx, b); break
            if cand: break
        if cand is None: return ("compressed", X, Z, len(picks))
        idx, xb = cand; A = As[idx]
        if rank_rows(A) > R: return ("highrank", A, None, len(picks))
        picks.append((idx, xb, list(Z)))
        X = kernel(A, m, X); Z = reduce_basis(Z + A)
        if len(picks) == 2 * R + 1:
            # backward choice of coefficients: combination with rank > R
            comb = [0] * m; chosen = []
            for p in range(len(picks) - 1, -1, -1):
                with_p = [a ^ b for a, b in zip(comb, As[picks[p][0]])]
                if rank_rows(with_p) > rank_rows(comb): comb = with_p; chosen.append(p)
            return ("highrank-combination", comb, None, len(picks))
cnt = {"highrank": 0, "highrank-combination": 0, "compressed": 0}
for trial in range(600):
    nrows = random.randint(5, 10); m = random.randint(5, 10); R = random.randint(1, 2); dimS = random.randint(1, 5)
    mode = random.choice(("generic", "planted", "planted", "lowrank-members"))
    if mode == "generic": As = [[random.getrandbits(nrows) for _ in range(m)] for _ in range(dimS)]
    elif mode == "planted":                                      # all matrices map a large X0 into a small Z0
        z0 = [random.getrandbits(nrows) for _ in range(random.randint(1, 2 * R))]; free = random.sample(range(m), random.randint(0, 2))
        As = []
        for _ in range(dimS):
            A = []
            for j in range(m):
                v = random.getrandbits(nrows) if j in free else 0
                if j not in free:
                    for z in z0:
                        if random.random() < 0.5: v ^= z
                A.append(v)
            As.append(A)
    else:                                                        # each member has rank <= R but they are unrelated
        As = []
        for _ in range(dimS):
            zs = [random.getrandbits(nrows) for _ in range(R)]; A = []
            for j in range(m):
                v = 0
                for z in zs:
                    if random.random() < 0.5: v ^= z
                A.append(v)
            As.append(A)
    res = pick_algorithm(As, nrows, m, R)
    if res[0].startswith("highrank"): assert rank_rows(res[1]) > R
    else:
        X, Z = res[1], res[2]
        assert m - len(X) <= 2 * R * R and len(Z) <= 2 * R * R and res[3] <= 2 * R
        for coef in range(1 << dimS):                            # every matrix of the space maps X into Z
            for b in X:
                v = 0
                for i in range(dimS):
                    if (coef >> i) & 1: v ^= mat_apply(As[i], b, m)
                assert in_span(Z, v)
    cnt[res[0]] += 1
print(f"  600 spaces of matrices: outcomes {cnt}; every returned matrix has rank > R; every compression is valid for all matrices of the space and within 2R^2")

print("Q4")
ok = 0
for trial in range(200):
    w = random.randint(4, 6); k = 4
    Q = [[random.getrandbits(w) & ((1 << w) - (1 << (i + 1))) for i in range(w)] for _ in range(k)]
    lin = [random.getrandbits(w) for _ in range(k)]
    def F(r):
        out = 0
        for j in range(k):
            v = par(lin[j] & r)
            for i in range(w):
                if (r >> i) & 1: v ^= par(Q[j][i] & r)
            out |= v << j
        return out
    L = reduce_basis([random.getrandbits(w) for _ in range(random.randint(1, 3))])
    V = reduce_basis([F(a ^ b) ^ F(a) ^ F(b) ^ F(0) for a in L for b in L])      # span of the polar form on L x L
    Lall = [0]
    for b in L: Lall += [x ^ b for x in Lall]
    for c in range(1 << w):
        for l1 in Lall:
            for l2 in Lall:
                assert in_span(V, F(c ^ l1 ^ l2) ^ F(c ^ l1) ^ F(c ^ l2) ^ F(c))
    ok += 1
print(f"  {ok} random quadratic maps and subspaces L: with V the span of the polar form on L x L, the map is affine modulo V on every coset of L")

print("Q5")
for d in (2, 5, 20, 100):
    t = 8 * d * d; R = d * t; l = d * t * t + d * 2 * R * R; dimV = l; h = d - 1
    total = h * d * (1 + l) + d * (1 + l + l * l) + dimV
    print(f"  d = {d}: t <= {t}, R = {R}; codimension of L and dim V <= {l} = {l / d ** 7:.1f} d^7 (<= 192 d^7: {l <= 192 * d ** 7}); "
          f"dimension to avoid <= {total:.3e} = {total / d ** 15:.0f} d^15 (< 100000 d^15: {total < 100000 * d ** 15})")
