#!/usr/bin/env python3
"""Project 179, part B (posts 20343815, 20343921, 20343929): exact small checks.
Boolean D on W bits as a 0/1 table, variable i = bit i of the index; exact rationals.

H1  mu(p) = E[D(x) D(x + (z,0)) (-1)^(p.z)]; mu(p) = sum of the children; restricting bit 0 to a
    parity on the next bits changes the density by exactly the Walsh coefficient at (1, tau, 0..0),
    and |coefficient| <= sqrt(mu(1 tau)).
H2  The forward chain at scaled parameters (k = 1, share 3/4, threshold theta = 1/16, s = ceil(ln 16 / ln(4/3)) + 1,
    W = 13) against an adversarial legal selector: final mass < theta, loss < sqrt(theta) per round.
H3  Converse margin: if 0^k or 1^k is a forbidden child (share >= 1 - 1/(2k), k >= 2) it beats the
    other by >= mu(p)/2.
H4  Shearing: the substitution x_0 = y_0 + sum p_j y_j moves frequency prefix p to (1,0,..,0) and
    preserves child masses; inserted unused variables do not change them.
H5  20343921: the angle bound >= 1/(5 sqrt N); the residual inequality on random and planted D;
    the protocol case (communication <= |I| - 1 gives an exact relation).
H6  20343929 at scaled R: for D = H(a, Q_1..Q_h) with k > h(R+1) the chosen t has b-marginal
    <= 2^(h-R-1); the comparison example mu(1s) = density/4; and my linear-layer remark."""
import itertools, random, sys
from fractions import Fraction as Fr
from math import sqrt, log, ceil
sys.path.insert(0, ".")
from lemma_core import reduce_basis, in_span, rank, nullspace_functionals, dot, algorithm
random.seed(1790)
par = lambda x: bin(x).count("1") & 1
def wht(tab):
    f = list(tab); h = 1
    while h < len(f):
        for i in range(0, len(f), 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    return f                                                     # f[alpha] = sum_x D(x) (-1)^(alpha.x); coefficient = f / 2^W
def mass(f, W, mask, val):                                       # sum of squared normalized coefficients over alpha with alpha & mask == val
    return Fr(sum(c * c for a, c in enumerate(f) if a & mask == val), 4 ** W)
def rand_table(W):
    mode = random.choice(("random", "sparse", "parityish", "junta"))
    if mode == "random": return [random.randrange(2) for _ in range(1 << W)]
    if mode == "sparse": return [int(random.random() < 0.15) for _ in range(1 << W)]
    if mode == "parityish":
        a = random.randrange(1, 1 << W); g = [int(random.random() < 0.9) for _ in range(1 << W)]
        return [g[x] & (par(a & x) ^ 1) for x in range(1 << W)]
    m = random.randrange(1, 1 << W) & random.randrange(1, 1 << W) | 1; g = {}
    return [g.setdefault(x & m, random.randrange(2)) for x in range(1 << W)]

print("H1")
cnt = 0
for trial in range(60):
    W = random.randint(4, 8); D = rand_table(W); f = wht(D); n = 1 << W
    l = random.randint(1, W - 1); p = random.randrange(1 << l) | 1; pm = (1 << l) - 1
    direct = Fr(sum(D[x] * D[x ^ z] * (1 - 2 * par(p & z)) for x in range(n) for z in range(1 << l)), n << l)
    mu = mass(f, W, pm, p); assert mu == direct and mu >= 0
    kk = random.randint(1, W - l); cm = ((1 << (l + kk)) - 1)
    assert mu == sum(mass(f, W, cm, p | (t << l)) for t in range(1 << kk))
    tau = random.randrange(1 << (l + kk - 1)); alpha = 1 | (tau << 1)            # restrict bit 0 to tau . (next bits)
    newdens = Fr(sum(D[(par(tau & y)) | (y << 1)] for y in range(n >> 1)), n >> 1)
    coef = Fr(f[alpha], n); assert newdens - Fr(sum(D), n) == coef
    assert coef * coef <= mass(f, W, cm, alpha & cm) or (alpha & ~cm); cnt += 1
print(f"  {cnt} functions (W = 4..8): the correlation formula for mu(p); mu(p) = sum over children; restriction shifts the density by exactly the Walsh coefficient, whose square is <= the prefix mass")

print("H2")
theta = Fr(1, 16); k = 1; rho = Fr(3, 4); s = ceil(log(16) / log(4 / 3)) + 1; rounds = 0; worst = 0.0; abst = 0
for trial in range(12):
    W = 13; D = rand_table(W)
    while W >= 1 + s * k:
        f = wht(D); p = 1; l = 1; ok = True
        for step in range(s):
            mp = mass(f, W, (1 << l) - 1, p); best = None
            for t in range(1 << k):
                mt = mass(f, W, (1 << (l + k)) - 1, p | (t << l))
                forbidden = mp >= theta and mt >= rho * mp
                if not forbidden and (best is None or mt > best[0]): best = (mt, t)
            assert best is not None                              # share 3/4: at most one child is forbidden
            p |= best[1] << l; l += k
        final = mass(f, W, (1 << l) - 1, p); assert final < theta
        tau = p >> 1; old = Fr(sum(D), 1 << W)
        D = [D[par(tau & y) | (y << 1)] for y in range(1 << (W - 1))]; W -= 1
        loss = abs(Fr(sum(D), 1 << W) - old); assert loss == abs(Fr(f[p], 2 << W)) and loss * loss <= final
        worst = max(worst, float(loss)); rounds += 1
print(f"  12 functions, {rounds} rounds (scaled: k = 1, share 3/4, theta = 1/16, s = {s}, W = 13, 12): after s legal outputs chosen adversarially (largest legal child) the mass is < theta; each restriction changes the density by the coefficient, at most {worst:.3f} < sqrt(theta) = 0.25")
print(f"  sum over W' >= 1 of 1/(8 W'^2) = pi^2/48 = {3.141592653589793 ** 2 / 48:.4f} < 1/4")

print("H3")
cnt = 0; forb = 0
for trial in range(300):
    W = random.randint(4, 8); k = random.randint(2, 3); l = random.randint(1, W - k); D = rand_table(W); f = wht(D)
    if trial % 3 == 0:                                           # plant a dominant child at 0^k or 1^k
        g = rand_table(W); bm = ((1 << k) - 1) << l; c = random.choice((0, bm))
        D = [g[x & ~bm] & (1 if c == 0 else (par(x & bm) ^ 1 if k % 2 == 0 or True else 0)) for x in range(1 << W)]
        if c: D = [g[x & ~bm] * (par(x & bm) ^ 1) for x in range(1 << W)]
        f = wht(D)
    for p in range(1, 1 << l, 2):
        mp = mass(f, W, (1 << l) - 1, p); m0 = mass(f, W, (1 << (l + k)) - 1, p); m1 = mass(f, W, (1 << (l + k)) - 1, p | (((1 << k) - 1) << l))
        for a, b in ((m0, m1), (m1, m0)):
            if mp > 0 and a >= (1 - Fr(1, 2 * k)) * mp: assert a - b >= mp / 2; forb += 1
        cnt += 1
print(f"  {cnt} prefixes, {forb} with a dominant child among 0^k, 1^k (k = 2, 3): it beats the other by >= mu(p)/2")

print("H4")
cnt = 0
for trial in range(60):
    W = random.randint(5, 8); D = rand_table(W); f = wht(D); l = random.randint(2, W - 1); k = random.randint(1, W - l)
    p = random.randrange(1 << l) | 1
    Ds = [D[(y & ~1) | (par(p & y))] for y in range(1 << W)]   # x_0 = y_0 + sum_{j>=1} p_j y_j  (p_0 = 1, so parity of p & y)
    fs = wht(Ds); pad = random.randint(0, 2)
    Dp = [Ds[(y & ((1 << l) - 1)) | ((y >> (l + pad)) << l)] for y in range(1 << (W + pad))]      # unused variables after the prefix
    fp = wht(Dp)
    for t in range(1 << k):
        m = mass(f, W, (1 << (l + k)) - 1, p | (t << l))
        assert m == mass(fs, W, (1 << (l + k)) - 1, 1 | (t << l)) == mass(fp, W + pad, (1 << (l + pad + k)) - 1, 1 | (t << (l + pad)))
    cnt += 1
print(f"  {cnt} functions: after shearing, prefix p sits at (1,0,...,0) with the same child masses; inserted unused variables keep them")

print("H5")
mn = 9.0
for n in range(2, 5000):
    N = 2
    while N <= n:
        v = (sqrt((1 - 1 / (2 * n)) / N) - sqrt((1 - 1 / N) / (2 * n))) * sqrt(N); mn = min(mn, v); N *= 2
assert mn >= 0.2
print(f"  angle bound: sqrt(N) * (sqrt((1-1/(2n))/N) - sqrt((1-1/N)/(2n))) >= {mn:.4f} >= 1/5 for 2 <= n < 5000 and N = 2^i <= n")
cnt = 0; used = 0
for trial in range(300):
    W = random.randint(4, 7); l = random.randint(1, W - 2); kb = random.randint(2, W - l); D = rand_table(W)
    isz = random.randint(1, min(2, kb)); N = 1 << isz; I = [l + i for i in range(isz)]            # I inside the block, right after the prefix
    if trial % 2 == 0:                                           # plant: D = g(other bits) * [sigma . z = c]
        g = rand_table(W); sig = random.randrange(1, N); im = (N - 1) << l
        D = [g[x & ~im] * (par(sig & (x >> l)) ^ random.randrange(1) ) for x in range(1 << W)]
    f = wht(D); b = [random.randint(-3, 3) for _ in range(N)]
    if not any(b): b[0] = 1
    nb2 = sum(x * x for x in b)
    restmask = [x for x in range(1 << W) if (x >> l) & (N - 1) == 0]
    resid = Fr(sum(sum(b[z] * D[x | (z << l)] for z in range(N)) ** 2 for x in restmask), len(restmask))
    # best character
    corr = [sum(b[z] * (1 - 2 * par(sg & z)) for z in range(N)) ** 2 for sg in range(N)]     # N * nb2 * <chi, B>^2
    sg = max(range(N), key=lambda i: corr[i]); c2 = Fr(corr[sg], N * nb2); assert c2 >= Fr(1, N)
    t = sg                                                       # zero on the rest of the block
    for p in range(1, 1 << l, 2):
        mp = mass(f, W, (1 << l) - 1, p); mt = mass(f, W, (1 << (l + kb)) - 1, p | (t << l))
        if mp == 0: continue
        eps = 1 - mt / mp
        lower = sqrt(float(c2) * (1 - float(eps))) - sqrt((1 - float(c2)) * float(eps))
        if lower > 0:
            assert float(resid) >= nb2 * float(mp) * lower * lower - 1e-12; used += 1
        cnt += 1
print(f"  {cnt} (D, b, p) cases, {used} with a positive bound: residual >= |b|^2 mu(p) (c sqrt(1-eps) - sqrt((1-c^2) eps))^2, eps = 1 - share of the chosen child, c^2 >= 1/N")
def nullvec(rows, N):
    rows = [[Fr(x) for x in r] for r in rows]; piv = []; r0 = 0
    for c in range(N):
        pr = next((i for i in range(r0, len(rows)) if rows[i][c] != 0), None)
        if pr is None: continue
        rows[r0], rows[pr] = rows[pr], rows[r0]; iv = rows[r0][c]; rows[r0] = [x / iv for x in rows[r0]]
        for i in range(len(rows)):
            if i != r0 and rows[i][c] != 0:
                fct = rows[i][c]; rows[i] = [x - fct * y for x, y in zip(rows[i], rows[r0])]
        piv.append(c); r0 += 1
    free = [c for c in range(N) if c not in piv]
    if not free: return None
    v = [Fr(0)] * N; v[free[0]] = Fr(1)
    for i, c in enumerate(piv): v[c] = -rows[i][free[0]]
    return v
cnt = 0
for trial in range(80):
    isz = random.choice((2, 3)); N = 1 << isz; rest = 4; depth = isz - 1
    def build(dp):
        if dp == 0: return ("leaf", [random.randrange(2) for _ in range(1 << rest)])
        who = random.choice("AB"); fn = [random.randrange(2) for _ in range(N if who == "A" else 1 << rest)]
        return (who, fn, build(dp - 1), build(dp - 1))
    tree = build(depth)
    def run(node, z, y):
        while node[0] != "leaf": node = node[2 + (node[1][z] if node[0] == "A" else node[1][y])]
        return node[1][y]
    def leaves(node, cons):
        if node[0] == "leaf": return [cons]
        if node[0] == "B": return leaves(node[2], cons) + leaves(node[3], cons)
        return leaves(node[2], [c & (1 - node[1][z]) for z, c in enumerate(cons)]) + leaves(node[3], [c & node[1][z] for z, c in enumerate(cons)])
    vecs = leaves(tree, [1] * N); assert len(vecs) <= N // 2
    b = nullvec(vecs, N); assert b is not None and any(b)
    for y in range(1 << rest): assert sum(b[z] * run(tree, z, y) for z in range(N)) == 0
    cnt += 1
print(f"  {cnt} random protocols (|I| = 2, 3; communication |I| - 1; Bob's functions arbitrary): a common normal b of Alice's consistency vectors gives sum_z b_z D(z, rest) = 0 for every rest")

print("H6")
def run_quadratic(h, R, k, na, planted):
    W = na + k                                                   # variables: a = bits 0..na-1, block b = bits na..W-1
    Qs = []
    for j in range(h):
        up = [random.getrandbits(W) & ((1 << W) - (1 << (i + 1))) for i in range(W)]
        if planted:                                              # block rows interact only through one or two fixed forms
            lam = [random.getrandbits(k) | 1 for _ in range(random.randint(1, 2))]; ell = [random.getrandbits(W) for _ in lam]
            up = [random.getrandbits(na) & ((1 << na) - (1 << (i + 1))) if i < na else 0 for i in range(W)]
            extra = list(zip(lam, ell))
        else: extra = []
        lin = random.getrandbits(W)
        Qs.append((up, lin, extra))
    def Q(j, x):
        up, lin, extra = Qs[j]; v = par(lin & x)
        for i in range(W):
            if (x >> i) & 1: v ^= par(up[i] & x)
        for lam, ell in extra: v ^= par(lam & (x >> na)) & par(ell & x)
        return v
    Qt = [[Q(j, x) for x in range(1 << W)] for j in range(h)]
    def polar(j, x, y): return Qt[j][x ^ y] ^ Qt[j][x] ^ Qt[j][y] ^ Qt[j][0]
    # C[column c][parameter j] = k-bit column of M_(e_j): rows = block directions
    C = [[sum(polar(j, 1 << (na + i), 1 << c) << i for i in range(k)) for j in range(h)] for c in range(W)]
    V, U = algorithm(C, k, h, R); assert len(V) <= R * h
    perp = nullspace_functionals(V, k); assert len(perp) > h
    delta = [sum((Qt[j][u << na] ^ Qt[j][0]) << j for j in range(h)) for u in perp]
    # a nontrivial dependency among the delta vectors
    basis = []; u = None
    for idx, dv in enumerate(delta):
        tag = 1 << idx
        for bv, bt in basis:
            if dv ^ bv < dv: dv ^= bv; tag ^= bt
        if dv == 0:
            u = 0
            for i2 in range(len(perp)):
                if (tag >> i2) & 1: u ^= perp[i2]
            break
        basis.append((dv, tag)); basis.sort(reverse=True)
    assert u
    t = 1 << (u.bit_length() - 1); assert par(t & u) == 1
    lowcount = 0
    for beta in range(1 << h):
        cols = []
        for c in range(W):
            v = 0
            for j in range(h):
                if (beta >> j) & 1: v ^= C[c][j]
            cols.append(v)
        rk = rank(cols)
        ph = [1 - 2 * (sum(Qt[j][x] for j in range(h) if (beta >> j) & 1) & 1) for x in range(1 << W)]
        m = mass(wht(ph), W, ((1 << k) - 1) << na, t << na)
        assert m <= Fr(1, 2 ** rk)
        if rk <= R: assert m == 0; lowcount += 1
        else: assert m <= Fr(1, 2 ** (R + 1))
    worst = Fr(0)
    for rep in range(4):
        Ht = [random.randrange(2) for _ in range(1 << (na + h))] if rep else [1] * (1 << (na + h))
        D = [Ht[(x & ((1 << na) - 1)) | (sum(Qt[j][x] << j for j in range(h)) << na)] for x in range(1 << W)]
        m = mass(wht(D), W, ((1 << k) - 1) << na, t << na); assert m <= Fr(2 ** h, 2 ** (R + 1)); worst = max(worst, m)
    return lowcount, float(worst), 2.0 ** (h - R - 1)
res = []
for (h, R, k, na) in ((1, 1, 3, 4), (1, 2, 4, 4), (2, 1, 5, 4), (2, 2, 7, 3)):
    for planted in (True, True, False):
        res.append(((h, R, k, na, planted), run_quadratic(h, R, k, na, planted)))
for key, (lc, worst, bound) in res: print(f"  h = {key[0]}, R = {key[1]}, k = {key[2]} > h(R+1) = {key[0] * (key[1] + 1)}, |a| = {key[3]}, {'planted' if key[4] else 'random'}: {lc} of {2 ** key[0]} combinations of rank <= R (zero marginal at t); largest b-marginal of D at t over 4 outer functions {worst:.4f} <= 2^(h-R-1) = {bound:.4f}")
cnt = 0
for trial in range(40):
    kb = 3; nu = 3; W = 1 + kb + nu; sfreq = random.randrange(1, 1 << kb); P = [random.randrange(2) for _ in range(1 << nu)]
    D = [P[x >> (1 + kb)] & ((x & 1) ^ par(sfreq & (x >> 1))) for x in range(1 << W)]
    assert mass(wht(D), W, (1 << (1 + kb)) - 1, 1 | (sfreq << 1)) == Fr(sum(P), 4 << nu); cnt += 1
print(f"  comparison example, {cnt} cases: mu(1 s) = density(P)/4 exactly")
cnt = 0
for trial in range(60):
    na = 4; k = random.randint(2, 4); h = random.randint(1, k - 1); W = na + k
    lam = [random.getrandbits(k) for _ in range(h)]; ell = [random.getrandbits(na) for _ in range(h)]
    Ht = [random.randrange(2) for _ in range(1 << (na + h))]
    D = [Ht[(x & 15) | (sum((par(lam[j] & (x >> na)) ^ par(ell[j] & x)) << j for j in range(h)) << na)] for x in range(1 << W)]
    sp = reduce_basis(lam); t = next(t for t in range(1, 1 << k) if not in_span(sp, t))
    assert mass(wht(D), W, ((1 << k) - 1) << na, t << na) == 0; cnt += 1
print(f"  linear layer (mine), {cnt} cases with h < k: any t outside the span of the block parts of the h linear forms has b-marginal exactly 0, whatever H is")
