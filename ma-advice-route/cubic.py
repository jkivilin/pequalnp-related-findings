#!/usr/bin/env python3
"""Project 179, part B addendum (post 20343986, cubic layer): exact small checks.

K1  m(t)^4 <= E_(u,x,y) (-1)^T(u,x,y) for random cubic phases, every b-frequency t (T = third
    derivative, u restricted to the block).
K2  For any phase, block B, subspace X and L inside both: the B-marginal at t is at most the
    L-marginal at t|L, and the L-marginal is the average of the L-marginals on the cosets of X.
K3  The last stage end to end at scaled size: a cubic with no cubic monomial meeting L inside
    X (one coset bit); the L-relevant quadratic parts for both cosets lie in a 2-parameter
    family; the construction of 20343929 on that family (R = 1, dim L = 5 > g(R+1) = 4) gives
    one frequency whose L-marginal is <= 2^-R on each coset, hence the B-marginal too."""
import itertools, random, sys
from fractions import Fraction as Fr
sys.path.insert(0, ".")
from lemma_core import reduce_basis, in_span, rank, nullspace_functionals, algorithm
random.seed(1791)
par = lambda x: bin(x).count("1") & 1
def wht(tab):
    f = list(tab); h = 1
    while h < len(f):
        for i in range(0, len(f), 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    return f
def mass(f, W, mask, val): return Fr(sum(c * c for a, c in enumerate(f) if a & mask == val), 4 ** W)
def table(monos, W): return [sum(1 for m in monos if m & x == m) & 1 for x in range(1 << W)]
def rand_cubic(W, dens=0.3):
    return {sum(1 << i for i in S) for deg in range(1, 4) for S in itertools.combinations(range(W), deg) if random.random() < dens}

print("K1")
cnt = 0; ratio = 0.0
for trial in range(40):
    W = 7; k = 3; na = W - k; q = table(rand_cubic(W, random.choice((0.05, 0.2, 0.5))), W); f = wht([1 - 2 * v for v in q])
    tot = Fr(0)
    for u in range(1 << k):
        U = u << na; rows = []
        for i in range(W):
            r = 0
            for j in range(W):
                if i != j:
                    pts = [0, U, 1 << i, 1 << j, U ^ (1 << i), U ^ (1 << j), (1 << i) ^ (1 << j), U ^ (1 << i) ^ (1 << j)]
                    r |= (sum(q[p] for p in pts) & 1) << j
            rows.append(r)
        tot += Fr(1, 2 ** rank(rows))
    biasT = tot / (1 << k)
    for t in range(1 << k):
        m = mass(f, W, ((1 << k) - 1) << na, t << na); assert m ** 4 <= biasT; ratio = max(ratio, float(m ** 4 / biasT))
    cnt += 1
print(f"  {cnt} random cubics (W = 7, block 3): m(t)^4 <= bias of the trilinear form for all t (largest ratio {ratio:.3f})")

print("K2")
cnt = 0
for trial in range(60):
    W = 8; q = table(rand_cubic(W, 0.2), W) if trial % 2 else [random.randrange(2) for _ in range(1 << W)]
    f = wht([1 - 2 * v for v in q])
    Lm = 0b00111100 & ~random.choice((0, 4, 32)); Bm = 0b11111100; Xm = Lm | 0b00000011 | random.choice((0, 64))   # L inside B and X; cosets of X = the remaining bits
    cm = ((1 << W) - 1) & ~Xm; nx = bin(Xm).count("1")
    for t in [random.randrange(64) << 2 for _ in range(6)]:
        mB = mass(f, W, Bm, t); mL = mass(f, W, Lm, t & Lm); assert mB <= mL
        # coset marginals: fix the bits outside X
        acc = Fr(0); ncos = 0
        sub = cm
        vals = []; v = 0
        while True:
            vals.append(v)
            v = (v - cm) & cm
            if v == 0: break
        for v in vals:
            pts = [x for x in range(1 << W) if x & cm == v]
            # L-marginal on the coset: E over non-L X-coordinates of (E over L of phase * character)^2
            groups = {}
            for x in pts:
                key = x & Xm & ~Lm; s = (1 - 2 * q[x]) * (1 - 2 * par(x & t & Lm))
                groups[key] = groups.get(key, 0) + s
            nl = bin(Lm).count("1")
            acc += Fr(sum(g * g for g in groups.values()), len(groups) * 4 ** nl); ncos += 1
        assert acc / ncos == mL
    cnt += 1
print(f"  {cnt} phases (W = 8), 6 frequencies each: B-marginal <= L-marginal = average over the cosets of X of the coset L-marginals")

print("K3")
def select(Qt, nv, lpos, R):
    """20343929 on a family of quadratics given as tables on nv variables; block = positions lpos; returns a block frequency (as mask over variables)"""
    k = len(lpos); g = len(Qt)
    def polar(j, x, y): return Qt[j][x ^ y] ^ Qt[j][x] ^ Qt[j][y] ^ Qt[j][0]
    C = [[sum(polar(j, 1 << lpos[i], 1 << c) << i for i in range(k)) for j in range(g)] for c in range(nv)]
    V, U = algorithm(C, k, g, R); assert len(V) <= R * g
    perp = nullspace_functionals(V, k); assert len(perp) > g
    def lift(u): return sum(1 << lpos[i] for i in range(k) if (u >> i) & 1)
    delta = [sum((Qt[j][lift(u)] ^ Qt[j][0]) << j for j in range(g)) for u in perp]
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
    return 1 << lpos[u.bit_length() - 1]
cnt = 0; zero = 0; worst = Fr(0)
for trial in range(30):
    W = 8; Lm = 0b01111100; lpos = [2, 3, 4, 5, 6]; R = 1
    q = rand_cubic(W, random.choice((0.15, 0.4)))
    q = {m for m in q if not (bin(m).count("1") == 3 and not (m >> 7) and (m & Lm))}        # no cubic monomial meeting L inside X = bits 0..6
    if trial % 2: q = {m for m in q if not (bin(m & 0x7f).count("1") == 2 and (m & Lm) and random.random() < 0.85)}   # mostly low rank
    parts = []
    for v in (0, 1):
        mono = set()
        for m in q:
            if (m >> 7) and not v: continue
            mono ^= {m & 0x7f}
        parts.append({m for m in mono if m & Lm})                 # the terms that involve L
        assert all(bin(m).count("1") <= 2 for m in parts[-1])     # they are quadratic
    fam = [table(parts[0], 7), table(parts[0] ^ parts[1], 7)]     # true members: (1,0) and (1,1)
    tau = select(fam, 7, lpos, R)
    qt = table(q, W); f = wht([1 - 2 * x for x in qt]); cos = []
    for v in (0, 1):
        fv = wht([1 - 2 * qt[x | (v << 7)] for x in range(128)]); m = mass(fv, 7, Lm, tau); cos.append(m)
        fq = wht([1 - 2 * x for x in table(parts[v], 7)]); assert m == mass(fq, 7, Lm, tau)   # L-free terms do not matter
        assert m <= Fr(1, 2 ** R); zero += (m == 0)
    for ext in (0, 0x80):
        mB = mass(f, W, Lm | 0x80, tau | ext); assert mB <= sum(cos) / 2 <= Fr(1, 2 ** R); worst = max(worst, mB)
    cnt += 1
print(f"  {cnt} planted cubics (W = 8, dim L = 5, one coset bit, R = 1): the L-relevant parts are quadratic and equal in marginal to the full phase on each coset; "
      f"the chosen frequency has coset L-marginal <= 2^-R on both cosets ({zero} of {2 * cnt} exactly 0); B-marginal at both extensions <= the average (largest {float(worst):.4f})")
