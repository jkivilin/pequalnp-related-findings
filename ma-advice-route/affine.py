#!/usr/bin/env python3
"""Project 174: exact small checks for post 20343168 (everything by enumeration of the cube).

Objects: tapes r in {0,1}^w, a k x h matrix M(r) and a vector p(r) of polynomials of degree
<= d over F_2; A(r) = p(r) + im M(r).  A word y is *safe with margin eta* if y is outside A(r)
for at least an eta fraction of the tapes (then no choice of the h free wires can make the
sampler print y with probability above 1 - eta).

Y1  Claim 1: for random instances with full column rank at a tape u and y outside A(u),
    some (h+1)-minor of [M | y + p] is 1 at u, and y is safe with margin 2^(-(h+1)d).
Y2  Claim 2: h = n - 1, d = 1 chain example, n = 3..9: full column rank at every tape; the
    zero word is outside A(all-ones) yet lies in A(r) for all other tapes (so it can have
    probability 1 - 2^(-n)); the honest wires print zero with exactly that probability.
Y3  (mine) Low-degree left-kernel vectors: when k N_e > h N_(e+d) (N_j = number of multilinear
    monomials of degree <= j), linear algebra finds mu(r) of degree <= e with mu^T M = 0 on the
    cube, and a word y for which g(r) = mu(r)^T (y + p(r)) is not identically zero; y is then
    safe with margin 2^(-(e+d)).  Instances with (h+1)d above this margin's exponent.
Y4  (mine) The family h = 1, p = 0: A(r) = {0, m(r)}; the words that are not safe with margin
    eta are exactly 0 and the words y with Pr[m(r) = y] > 1 - eta."""
import itertools, math, random
random.seed(174)

def monos(w, deg): return [frozenset(c) for j in range(deg + 1) for c in itertools.combinations(range(w), j)]
def rand_poly(w, deg, dens=0.5): return {mn for mn in monos(w, deg) if random.random() < dens}
def ev(poly, r): return sum(1 for mn in poly if all(r[i] for i in mn)) & 1
def tapes(w): return list(itertools.product((0, 1), repeat=w))
def rank_cols(cols):                       # cols: list of ints (bitmask over k rows)
    basis = []
    for c in cols:
        for b in basis: c = min(c, c ^ b)
        if c: basis.append(c)
    return basis
def in_span(basis, x):
    for b in basis: x = min(x, x ^ b)
    return x == 0
def instance(w, k, h, d):
    M = [[rand_poly(w, d) for _ in range(h)] for _ in range(k)]; p = [rand_poly(w, d) for _ in range(k)]
    return M, p
def cols_at(M, r, k, h): return [sum(ev(M[i][j], r) << i for i in range(k)) for j in range(h)]
def pvec(p, r, k): return sum(ev(p[i], r) << i for i in range(k))
def outside_fraction(M, p, y, w, k, h):
    T = tapes(w); cnt = 0
    for r in T:
        cnt += not in_span(rank_cols(cols_at(M, r, k, h)), y ^ pvec(p, r, k))
    return cnt / len(T)
def det2(rows):                            # determinant over F_2 of a square 0/1 matrix given as list of lists
    rows = [row[:] for row in rows]; n = len(rows)
    for c in range(n):
        piv = next((i for i in range(c, n) if rows[i][c]), None)
        if piv is None: return 0
        rows[c], rows[piv] = rows[piv], rows[c]
        for i in range(c + 1, n):
            if rows[i][c]: rows[i] = [a ^ b for a, b in zip(rows[i], rows[c])]
    return 1

print("Y1")
cnt = 0; worst = 9.0
while cnt < 200:
    w = random.randint(5, 8); h = random.randint(1, 2); k = h + random.randint(1, 3); d = random.randint(1, 2)
    if (h + 1) * d >= w: continue
    M, p = instance(w, k, h, d); u = tuple(random.randrange(2) for _ in range(w))
    bas = rank_cols(cols_at(M, u, k, h))
    if len(bas) < h: continue
    ys = [y for y in range(1 << k) if not in_span(bas, y ^ pvec(p, u, k))]
    y = random.choice(ys)
    rowsets = [I for I in itertools.combinations(range(k), h + 1)
               if det2([[ev(M[i][j], u) for j in range(h)] + [((y >> i) & 1) ^ ev(p[i], u)] for i in I])]
    assert rowsets
    frac = outside_fraction(M, p, y, w, k, h); assert frac >= 2.0 ** -((h + 1) * d)
    worst = min(worst, frac * 2 ** ((h + 1) * d)); cnt += 1
print(f"  {cnt} random instances: a minor equal to 1 at u exists and y is outside A(r) on at least 2^(-(h+1)d) of the tapes (least ratio to that bound: {worst:.2f})")

print("Y2")
for n in range(3, 10):
    T = tapes(n); ones = tuple([1] * n); full = True; zero_in = 0; honest_zero = 0
    for r in T:
        # rows i < n: e_i + r_i e_(i-1) on wires v_1..v_(n-1); row n: r_n e_(n-1); p = r_1 e_1
        cols = []
        for j in range(1, n):                      # column of v_j: appears in row j with 1 and in row j+1 with r_(j+1)
            c = 1 << (j - 1)
            if r[j]: c |= 1 << j
            cols.append(c)
        bas = rank_cols(cols); full &= len(bas) == n - 1
        zero_in += in_span(bas, r[0])              # y + p(r) with y = 0, p = r_1 e_1
        honest_zero += not all(r)
    cols1 = [(1 << (j - 1)) | (1 << j) for j in range(1, n)]
    out_at_ones = not in_span(rank_cols(cols1), 1)
    assert full and out_at_ones and zero_in == len(T) - 1 and honest_zero == len(T) - 1
print("  n = 3..9: rank n - 1 at every tape; zero is outside A(all-ones) and inside A(r) for every other tape; the honest wires print zero with probability exactly 1 - 2^(-n)")

print("Y3")
def left_kernel_lowdeg(M, w, k, h, e):
    ms = monos(w, e); T = tapes(w)
    unknowns = [(i, mn) for i in range(k) for mn in ms]
    rows = []
    for r in T:
        act = [all(r[x] for x in mn) for mn in ms]
        for j in range(h):
            row = 0
            for idx, (i, mn) in enumerate(unknowns):
                if act[ms.index(mn)] and ev(M[i][j], r): row |= 1 << idx
            rows.append(row)
    # null space of the system rows . x = 0 over F_2
    nvar = len(unknowns); piv = {}
    for row in rows:
        for c, b in piv.items():
            if (row >> c) & 1: row ^= b
        if row:
            c = row.bit_length() - 1; piv = {cc: (bb ^ row if (bb >> c) & 1 else bb) for cc, bb in piv.items()}; piv[c] = row
    free = [c for c in range(nvar) if c not in piv]
    if not free: return None
    f = free[0]; x = 1 << f
    for c, b in piv.items():
        if (b >> f) & 1: x |= 1 << c
    mu = [set() for _ in range(k)]
    for idx, (i, mn) in enumerate(unknowns):
        if (x >> idx) & 1: mu[i].add(mn)
    return mu
cnt = 0; beyond = 0
N = lambda w, j: sum(math.comb(w, i) for i in range(j + 1))
while cnt < 40:
    w = random.randint(4, 6); h = random.randint(1, 2); d = random.randint(1, 2); e = random.randint(0, 1)
    kmin = h * N(w, e + d) // N(w, e) + 1
    if kmin > 14: continue
    k = kmin; M, p = instance(w, k, h, d)
    mu = left_kernel_lowdeg(M, w, k, h, e)
    assert mu is not None and any(mu)
    T = tapes(w)
    assert all(sum(ev(mu[i], r) & ev(M[i][j], r) for i in range(k)) % 2 == 0 for r in T for j in range(h))
    i0 = next(i for i in range(k) if any(ev(mu[i], r) for r in T))
    def gfrac(y): return sum(sum(ev(mu[i], r) & (((y >> i) & 1) ^ ev(p[i], r)) for i in range(k)) % 2 for r in T) / len(T)
    y = 0 if gfrac(0) > 0 else (1 << i0)
    gf = gfrac(y); assert gf >= 2.0 ** -(e + d)
    assert outside_fraction(M, p, y, w, k, h) >= gf
    beyond += (h + 1) * d > e + d; cnt += 1
print(f"  {cnt} random instances with k N_e > h N_(e+d): a left-kernel vector of degree <= e was found, some word has a certificate of density >= 2^(-(e+d)) "
      f"and is outside A(r) at least that often; in {beyond} of them (h+1)d exceeds e + d")

print("Y4")
cnt = 0
for trial in range(60):
    w = random.randint(4, 7); k = random.randint(2, 5); T = tapes(w)
    # coordinates near-constant or not: constant, constant plus a sparse product, or random
    m = []
    for i in range(k):
        kind = random.choice(("zero-ish", "one-ish", "random"))
        if kind == "random": m.append(rand_poly(w, 2))
        else:
            prod = {frozenset(random.sample(range(w), w - 1))}            # a product of w - 1 variables: density 2^-(w-1)
            m.append(prod if kind == "zero-ish" else prod ^ {frozenset()})
    eta = 2.0 ** -(w - 2)
    vals = [sum(ev(m[i], r) << i for i in range(k)) for r in T]
    for y in range(1 << k):
        outside = sum(1 for v in vals if y != 0 and y != v) / len(T)      # A(r) = {0, m(r)}
        unsafe = outside < eta
        assert unsafe == (y == 0 or sum(1 for v in vals if v == y) / len(T) > 1 - eta)
    cnt += 1
print(f"  {cnt} random instances with h = 1, p = 0: the words that are not safe are exactly 0 and any word that m(r) equals with probability above 1 - eta")
