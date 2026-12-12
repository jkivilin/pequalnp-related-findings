#!/usr/bin/env python3
"""Exact checks for project 132 (mixed moduli).

F_4 = {0, 1, w, w^2} coded 0, 1, 2, 3 (addition = XOR).  A ternary character on r bits is
x -> prod_i lam_i^(x_i) with lam_i in {1, w, w^2}.  F = sum of M characters with nonzero
coefficients.
C1 (post 20336553).  If F is not identically zero it is nonzero at a point of Hamming weight
   at most floor(log_{3/2} M).
C2 (post 20336601).  There is a set I of at most floor(log_{3/2} M) coordinates such that every
   setting outside I extends to a point where F is nonzero.  I is computed by the post's
   recursion and verified by brute force.
C3.  The same over F_3 with characters prod (+-1)^(x_i) (the order MOD3 o AND o MOD2): weight and
   set size at most floor(log_2 M); and the density of nonzeros is at least 1/M.
C4.  A gate "A x = b over F_3" of rank rho has density at most 2^-rho on the Boolean cube.
Random instances, all points enumerated."""
import itertools, random
from math import log, floor
MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
def table4(r, terms):                       # terms: list of (coef, lam tuple)
    T = [0] * (1 << r)
    for c, lam in terms:
        for x in range(1 << r):
            v = c
            for i in range(r):
                if (x >> i) & 1: v = MUL[v][lam[i]]
            T[x] ^= v
    return T
def fixed_set(terms, r, mul, sub, nvals, zero):
    """the recursion of 20336601; returns a list of coordinates"""
    terms = merge(terms, sub, zero)
    if not terms: return None
    for i in range(r):
        cnt = {}
        for c, lam in terms: cnt[lam[i]] = cnt.get(lam[i], 0) + 1
        a = max(cnt, key=cnt.get)
        new = [(sub(mul(c, lam[i]), mul(c, a)), lam[:i] + (nvals[0],) + lam[i + 1:]) for c, lam in terms if lam[i] != a]
        new = merge(new, sub, zero)
        if new:
            rest = fixed_set(new, r, mul, sub, nvals, zero)
            return [i] + rest
    return []
def merge(terms, sub, zero):
    d = {}
    for c, lam in terms:
        d[lam] = add_generic(d.get(lam, zero), c)
    return [(c, lam) for lam, c in d.items() if c != zero]

print("C1 / C2  (F_4, ternary characters)")
add_generic = lambda a, b: a ^ b
random.seed(1); worst_w = worst_I = 0; cases = 0
for trial in range(1500):
    r = random.randint(3, 9); M = random.randint(1, 12)
    terms = [(random.randint(1, 3), tuple(random.randint(1, 3) for _ in range(r))) for _ in range(M)]
    if trial % 3 == 0:                      # structured: few distinct factors, to force cancellations
        terms = [(c, tuple(random.choice((1, 2)) if random.random() < 0.3 else 1 for _ in range(r))) for c, _ in terms]
    terms = merge(terms, None, 0); M = len(terms)
    T = table4(r, terms)
    if not any(T): continue
    bound = floor(log(M) / log(1.5) + 1e-9)
    wmin = min(bin(x).count("1") for x in range(1 << r) if T[x])
    assert wmin <= bound, (wmin, bound, M)
    I = fixed_set(terms, r, lambda a, b: MUL[a][b], lambda a, b: a ^ b, (1,), 0)
    assert I is not None and len(I) <= bound and len(set(I)) == len(I)
    mask = sum(1 << i for i in I)
    for z in range(1 << r):
        if z & mask: continue
        assert any(T[z | u] for u in range(1 << r) if u & ~mask == 0), "outside setting without extension"
    worst_w = max(worst_w, wmin - bound); worst_I = max(worst_I, len(I) - bound); cases += 1
print(f"  {cases} nonzero sums (r <= 9, M <= 12): least weight <= floor(log_1.5 M) always; the recursion's set I has "
      f"size <= floor(log_1.5 M) and every outside setting extends to a nonzero")

print("C3  (F_3, parity characters)")
add_generic = lambda a, b: (a + b) % 3
random.seed(2); cases = 0; mind = 1.0
for trial in range(1500):
    r = random.randint(3, 9); M = random.randint(1, 12)
    terms = [(random.randint(1, 2), tuple(random.choice((1, 2)) for _ in range(r))) for _ in range(M)]   # 2 = -1
    terms = merge(terms, None, 0); M = len(terms)
    if not terms: continue
    T = [0] * (1 << r)
    for c, lam in terms:
        for x in range(1 << r):
            v = c
            for i in range(r):
                if (x >> i) & 1 and lam[i] == 2: v = (-v) % 3
            T[x] = (T[x] + v) % 3
    nz = sum(1 for v in T if v)
    assert nz * M >= 1 << r                 # uncertainty principle: density >= 1/M
    bound = floor(log(M, 2) + 1e-9)
    assert min(bin(x).count("1") for x in range(1 << r) if T[x]) <= bound
    I = fixed_set(terms, r, lambda a, b: (a * b) % 3, lambda a, b: (a - b) % 3, (1,), 0)
    assert len(I) <= bound
    mask = sum(1 << i for i in I)
    for z in range(1 << r):
        if z & mask: continue
        assert any(T[z | u] for u in range(1 << r) if u & ~mask == 0)
    cases += 1; mind = min(mind, nz * M / (1 << r))
print(f"  {cases} sums: nonzeros have density >= 1/M (least density*M seen {mind:.2f}), least weight and |I| <= floor(log_2 M), "
      f"every outside setting extends")

print("C4")
random.seed(3); cases = 0
for trial in range(3000):
    r = random.randint(2, 9); eq = random.randint(1, 5)
    A = [[random.randrange(3) for _ in range(r)] for _ in range(eq)]; b = [random.randrange(3) for _ in range(eq)]
    M = [row[:] for row in A]; rk = 0
    for c in range(r):
        p = next((i for i in range(rk, eq) if M[i][c]), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; inv = M[rk][c]            # 1 or 2, self-inverse
        M[rk] = [(v * inv) % 3 for v in M[rk]]
        for i in range(eq):
            if i != rk and M[i][c]: f = M[i][c]; M[i] = [(v - f * u) % 3 for v, u in zip(M[i], M[rk])]
        rk += 1
    cnt = sum(1 for x in range(1 << r) if all(sum(A[i][j] * ((x >> j) & 1) for j in range(r)) % 3 == b[i] for i in range(eq)))
    assert cnt * (1 << rk) <= 1 << r; cases += 1
print(f"  {cases} random systems over F_3: Boolean solutions number at most 2^(r - rank)")
