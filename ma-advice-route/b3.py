#!/usr/bin/env python3
"""Project 179, part B3 (posts 20344100 and 20344083): exact small checks.

S1  20344100: for D invariant under maps (a,b) -> (a, B_j(a,b)) that permute b at each a, the
    b-marginal at t is <= F(t) = E_(a,b) (E_j chi_t(B_j))^2 for every t, and the average of F over
    all t is the collision probability; affine-cell instances with quadratic directions.
S2  The powering small-bias set t_l = lambda(y x^l) over GF(2^r): exact largest bias <= (k-1)/2^r.
S3  The Gauss-sum elimination step.
Q1  20344083: m(t)^8 <= bias of the fourth derivative on B x E^3 for random quartic phases.
Q2  The high bit of sum_(a<b) beta_ab x_a x_b mod 4: its fourth derivative is the sum of the three
    pairings of beta with itself; the mod-4 sum has additive degree <= 3, and its third
    derivative is an even constant.
Q3  hb(sum of Z_4 values) = sum of high bits + e_2(low bits) mod 2.
Q4  Mod-4 cubic phases i^P, P = sum kappa_ab x_a x_b + lambda.x + 2 * (binary cubic) mod 4: the third
    derivative is 2*tau with tau binary and independent of the base point, and
    m(t)^4 <= E_(u,x,y) (-1)^tau(u,x,y) for all t.
Q5  The tensor identity sum A_i (x) c_i + c_i (x) A_i = 0 with independent c_i forces A_i = sum_j s_ij c_j,
    s symmetric (random instances of the linear algebra)."""
import itertools, random, sys
from fractions import Fraction as Fr
sys.path.insert(0, ".")
from lemma_core import reduce_basis, in_span, rank, GF
random.seed(1793)
par = lambda x: bin(x).count("1") & 1
def wht(tab):
    f = list(tab); h = 1
    while h < len(f):
        for i in range(0, len(f), 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    return f

print("S1")
cnt = 0; worst = 0.0
for trial in range(30):
    na, k = 3, 5; W = na + k
    s1 = [random.randrange(2) for _ in range(8)]; s2 = [random.randrange(2) for _ in range(8)]       # arbitrary (so at most cubic) in a; quadratic when chosen so
    if trial % 2:                                                                                    # force quadratic in a
        def quad():
            c = [random.randrange(2) for _ in range(7)]
            return [(c[0] ^ (c[1] & a) ^ (c[2] & (a >> 1)) ^ (c[3] & (a >> 2)) ^ (c[4] & a & (a >> 1)) ^ (c[5] & a & (a >> 2)) ^ (c[6] & (a >> 1) & (a >> 2))) & 1 for a in range(8)]
        s1, s2 = quad(), quad()
    def v1(a, b): return 1 | (s1[a] << 2)                                    # e_1 + s1(a) e_3
    def v2(a, b): return 2 | ((((b >> 4) & 1) ^ s2[a]) << 3)                 # e_2 + (b_5 + s2(a)) e_4
    def Bj(j, a, b): return b ^ (v1(a, b) if j & 1 else 0) ^ (v2(a, b) if j & 2 else 0)
    for a in range(8):
        for j in range(4): assert sorted(Bj(j, a, b) for b in range(32)) == list(range(32))      # permutations
    Ht = {}
    def inv(a, b): return (a, (b >> 4) & 1, ((b >> 2) & 1) ^ (s1[a] & b & 1), ((b >> 3) & 1) ^ ((((b >> 4) & 1) ^ s2[a]) & (b >> 1) & 1))
    D = [[Ht.setdefault(inv(a, b), random.randrange(2)) for b in range(32)] for a in range(8)]
    for a in range(8):
        for b in range(32):
            for j in range(4): assert D[a][Bj(j, a, b)] == D[a][b]                                 # invariance
    coll = Fr(sum(1 for a in range(8) for b in range(32) for i in range(4) for j in range(4) if Bj(i, a, b) == Bj(j, a, b)), 8 * 32 * 16)
    assert coll == Fr(1, 4)
    Fs = []
    for t in range(32):
        m = Fr(sum(sum(D[a][b] * (1 - 2 * par(t & b)) for b in range(32)) ** 2 for a in range(8)), 8 * 32 * 32)
        F = Fr(sum(sum(1 - 2 * par(t & Bj(j, a, b)) for j in range(4)) ** 2 for a in range(8) for b in range(32)), 8 * 32 * 16)
        assert m <= F; Fs.append((F, m))
    assert sum(f for f, _ in Fs) / 32 == coll
    F, m = min(Fs); assert F <= coll and m <= coll; worst = max(worst, float(m)); cnt += 1
print(f"  {cnt} affine-cell instances (3 + 5 bits, two direction fields, one depending on b): the shifts are D-preserving permutations; marginal(t) <= F(t) for all t; "
      f"average of F = collision probability = 1/4; at the least F the marginal is at most {worst:.4f}")

print("S2")
for (r, k) in ((4, 5), (5, 6), (5, 9)):
    Fd = GF(r); q = 1 << r; lam = 1 + (1 << (r - 1)); worst = 0
    ts = []
    for x in range(q):
        pw = [1]
        for l in range(1, k): pw.append(Fd.mul(pw[-1], x))
        for y in range(q): ts.append(sum(par(lam & Fd.mul(y, pw[l])) << l for l in range(k)))
    for v in range(1, 1 << k): worst = max(worst, abs(sum(1 - 2 * par(v & t) for t in ts)))
    assert Fr(worst, q * q) <= Fr(k - 1, q)
    print(f"  GF(2^{r}), k = {k}: {q * q} strings, largest bias {worst}/{q * q} <= (k-1)/2^r = {k - 1}/{q}")

print("S3")
for S in range(2):
    for L in range(2):
        for R in range(2):
            assert Fr(sum(1 - 2 * ((u & v) ^ (u & L) ^ (v & R) ^ S) for u in range(2) for v in range(2)), 4) == Fr(1 - 2 * (S ^ (L & R)), 2)
print("  E_(u,v) (-1)^(uv + uL + vR + S) = (-1)^(S + LR)/2 for all values")

def poly_table(W, maxdeg, dens):
    monos = [sum(1 << i for i in S) for deg in range(1, maxdeg + 1) for S in itertools.combinations(range(W), deg) if random.random() < dens]
    return [sum(1 for m in monos if m & x == m) & 1 for x in range(1 << W)]
print("Q1")
cnt = 0; ratio = 0.0
for trial in range(25):
    W = 6; k = 2; na = W - k; q = poly_table(W, 4, random.choice((0.05, 0.15, 0.4))); f = wht([1 - 2 * v for v in q]); tot = Fr(0)
    for u in range(1 << k):
        U = u << na
        for x in range(1 << W):
            rows = []
            for i in range(W):
                r = 0
                for j in range(W):
                    if i != j:
                        acc = 0
                        for s in range(16):
                            p = (U if s & 1 else 0) ^ (x if s & 2 else 0) ^ ((1 << i) if s & 4 else 0) ^ ((1 << j) if s & 8 else 0); acc ^= q[p]
                        r |= acc << j
                rows.append(r)
            tot += Fr(1, 2 ** rank(rows))
    biasT = tot / (1 << (k + W))
    for t in range(1 << k):
        m = Fr(sum(c * c for al, c in enumerate(f) if (al >> na) == t), 4 ** W); assert m ** 8 <= biasT; ratio = max(ratio, float(m ** 8 / biasT))
    cnt += 1
print(f"  {cnt} random quartics (W = 6, block 2): m(t)^8 <= bias of the fourth derivative for all t (largest ratio {ratio:.3f})")

print("Q2")
cnt = 0
for trial in range(40):
    w = 6; beta = {(a, b): random.randrange(2) for a in range(w) for b in range(a + 1, w)}
    bil = lambda x, y: sum(beta[(a, b)] * (((x >> a) & (y >> b)) ^ ((x >> b) & (y >> a))) & 1 for (a, b) in beta) & 1
    s4 = [sum(beta[(a, b)] * ((x >> a) & (x >> b) & 1) for (a, b) in beta) % 4 for x in range(1 << w)]
    hb = [v >> 1 for v in s4]
    def dz4(tab, base, hs):
        tot = 0
        for s in range(1 << len(hs)):
            p = base
            for i, h in enumerate(hs):
                if (s >> i) & 1: p ^= h
            tot += (-1) ** (len(hs) - bin(s).count("1")) * tab[p]
        return tot % 4
    for rep in range(300):
        hs = [random.randrange(1 << w) for _ in range(4)]; base = random.randrange(1 << w)
        d = 0
        for s in range(16):
            p = base
            for i in range(4):
                if (s >> i) & 1: p ^= hs[i]
            d ^= hb[p]
        assert d == (bil(hs[0], hs[1]) & bil(hs[2], hs[3])) ^ (bil(hs[0], hs[2]) & bil(hs[1], hs[3])) ^ (bil(hs[0], hs[3]) & bil(hs[1], hs[2]))
        assert dz4(s4, base, hs) == 0                              # additive degree <= 3
        t3 = dz4(s4, base, hs[:3]); assert t3 % 2 == 0 and t3 == dz4(s4, 0, hs[:3])
    cnt += 1
print(f"  {cnt} alternating forms on 6 variables, 300 random derivative tuples each: fourth derivative of the high bit = the three pairings; the mod-4 sum has fourth derivative 0 and an even constant third derivative")

print("Q3")
for n in range(1, 7):
    for vals in itertools.product(range(4), repeat=n):
        lows = [v & 1 for v in vals]; e2 = sum(lows[i] & lows[j] for i in range(n) for j in range(i + 1, n))
        assert (sum(vals) % 4) >> 1 == (sum(v >> 1 for v in vals) + e2) % 2
print("  all tuples of up to 6 values in Z_4: high bit of the sum = sum of high bits + number of pairs of odd values, mod 2")

print("Q4")
cnt = 0; ratio = 0.0
for trial in range(30):
    W = 6; k = 3; na = W - k
    kap = {(a, b): random.randrange(4) for a in range(W) for b in range(a + 1, W)}; lam = [random.randrange(4) for _ in range(W)]
    cub = poly_table(W, 3, random.choice((0.0, 0.2)))
    P = [(sum(c * ((x >> a) & (x >> b) & 1) for (a, b), c in kap.items()) + sum(lam[a] * ((x >> a) & 1) for a in range(W)) + 2 * cub[x]) % 4 for x in range(1 << W)]
    def d3(base, h1, h2, h3):
        tot = 0
        for s in range(8):
            p = base ^ (h1 if s & 1 else 0) ^ (h2 if s & 2 else 0) ^ (h3 if s & 4 else 0); tot += (-1) ** (3 - bin(s).count("1")) * P[p]
        return tot % 4
    for rep in range(200):
        h = [random.randrange(1 << W) for _ in range(3)]; v = d3(0, *h); assert v % 2 == 0 and v == d3(random.randrange(1 << W), *h)
    E = [1 << i for i in range(W)]; tau = [[[d3(0, E[i], E[j], E[l]) // 2 for l in range(W)] for j in range(W)] for i in range(W)]
    for rep in range(200):                                        # trilinear
        h = [random.randrange(1 << W) for _ in range(3)]
        assert d3(0, *h) // 2 == sum(tau[i][j][l] for i in range(W) if (h[0] >> i) & 1 for j in range(W) if (h[1] >> j) & 1 for l in range(W) if (h[2] >> l) & 1) % 2
    tot = Fr(0)
    for u in range(1 << k):
        rows = [sum((sum(tau[na + i][j][l] for i in range(k) if (u >> i) & 1) & 1) << l for l in range(W)) for j in range(W)]
        tot += Fr(1, 2 ** rank(rows))
    biasT = tot / (1 << k)
    RE = [1, 0, -1, 0]; IM = [0, 1, 0, -1]
    for t in range(1 << k):
        acc = 0
        for a in range(1 << na):
            re = sum(RE[P[a | (b << na)]] * (1 - 2 * par(t & b)) for b in range(1 << k)); im = sum(IM[P[a | (b << na)]] * (1 - 2 * par(t & b)) for b in range(1 << k))
            acc += re * re + im * im
        m = Fr(acc, (1 << na) * 4 ** k); assert m ** 4 <= biasT; ratio = max(ratio, float(m ** 4 / biasT))
    cnt += 1
print(f"  {cnt} mod-4 cubic phases (W = 6, block 3): third derivative = 2*tau, tau binary trilinear and independent of the base point; m(t)^4 <= bias of tau on B x E^2 for all t (largest ratio {ratio:.3f})")

print("Q5")
cnt = 0
for trial in range(200):
    dim = 6; l = random.randint(1, 4); nA = l
    c = []
    while len(reduce_basis(c)) < l: c = [random.getrandbits(dim) | (1 << i) for i in range(l)]
    S = [[0] * l for _ in range(l)]
    for i in range(l):
        for j in range(i, l): S[i][j] = S[j][i] = random.randrange(2)
    good = trial % 2 == 0
    if not good:
        i, j = random.sample(range(l), 2) if l > 1 else (0, 0)
        if l > 1: S[i][j] ^= 1                                    # break the symmetry
    A = [0] * l
    for i in range(l):
        for j in range(l):
            if S[i][j]: A[i] ^= c[j]
    # the tensor sum_i A_i (x) c_i + c_i (x) A_i as a dim x dim bit matrix
    Tn = [0] * dim
    for i in range(l):
        for r in range(dim):
            if (A[i] >> r) & 1: Tn[r] ^= c[i]
            if (c[i] >> r) & 1: Tn[r] ^= A[i]
    zero = not any(Tn); sym = all(S[i][j] == S[j][i] for i in range(l) for j in range(l))
    assert zero == sym; cnt += 1
print(f"  {cnt} cases with independent c_i and A_i = sum_j s_ij c_j: the tensor vanishes exactly when s is symmetric")
