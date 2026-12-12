#!/usr/bin/env python3
"""Exact checks for post 20336633 (project 132, part 2).

U1.  Sums of M products over F_4 with arbitrary unary factors.  The post's procedure
     (dominant projective direction per coordinate; recurse on a dense difference, else put
     the rare-slice bits to one and the others to zero) is run as an algorithm with exact
     densities; the point it returns must be a nonzero of F.  The weight bound of the post
     is far above r at these sizes, so only the logic is tested.
U2.  The structural reduction: for a random coefficient matrix over F_3, rows R with two
     disjoint column bases U, V, maximal under adding one row and two columns.  Checked by
     enumeration: once the forms of R and the bits on U and V are fixed, every other row
     depends on at most one further bit.
U3.  Density: an AND of signed MOD3 tests whose matrix has such R of size t has density at
     most (sqrt(3)/2)^t.  Random gates, all points."""
import itertools, random
from math import sqrt
MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
INV = [None, 1, 3, 2]

def table(terms, coords):
    n = len(coords); T = [0] * (1 << n)
    for c, fac in terms:
        for x in range(1 << n):
            v = c
            for k, i in enumerate(coords):
                v = MUL[v][fac[i][(x >> k) & 1]]
                if not v: break
            T[x] ^= v
    return T
def direction(p):                 # normalise a nonzero pair up to scalar
    if p[0]: return (1, MUL[INV[p[0]]][p[1]])
    return (0, 1)
def clean(terms, coords):
    return [(c, fac) for c, fac in terms if c and all(fac[i] != (0, 0) for i in coords)]
def dominant(terms, i):
    cnt = {}
    for c, fac in terms: cnt[direction(fac[i])] = cnt.get(direction(fac[i]), 0) + 1
    return max(cnt, key=cnt.get)
def diff(terms, i, d):            # a*F(1) - b*F(0) with (a, b) = d
    out = []
    for c, fac in terms:
        v = MUL[d[0]][fac[i][1]] ^ MUL[d[1]][fac[i][0]]
        if v: out.append((MUL[c][v], fac))
    return out
def restrict0(terms, i):
    return [(MUL[c][fac[i][0]], fac) for c, fac in terms if fac[i][0]]

def solve(terms, coords):
    """returns dict coord -> bit with F != 0 there, following the post"""
    terms = clean(terms, coords); T = table(terms, coords)
    nz = sum(1 for v in T if v)
    assert nz
    r = len(coords)
    if r == 0: return {}
    rho_thr = nz / (1 << r) / (4 * r)
    dom = {i: dominant(terms, i) for i in coords}
    def lift(y, i, base_terms, base_coords):
        for bit in (0, 1):
            pt = dict(y); pt[i] = bit
            if value(base_terms, pt, base_coords): return pt
        raise AssertionError("lift failed")
    for i in coords:
        dt = clean(diff(terms, i, dom[i]), [c for c in coords if c != i])
        rest = [c for c in coords if c != i]
        Td = table(dt, rest)
        if dt and sum(1 for v in Td if v) >= rho_thr * (1 << len(rest)) and any(Td):
            y = solve(dt, rest)
            return lift(y, i, terms, coords)
    Z = [i for i in coords if dom[i][0] == 0]
    order = [i for i in coords if i not in Z]
    cur = terms; left = list(coords); fixed = {}
    for i in order:
        rest = [c for c in left if c != i]
        dt = clean(diff(cur, i, dom[i]), rest)
        Td = table(dt, rest)
        if dt and any(Td) and sum(1 for v in Td if v) >= rho_thr * (1 << len(rest)):
            y = solve(dt, rest)
            pt = lift(y, i, cur, left); pt.update(fixed); return pt
        cur = restrict0(cur, i); left = rest; fixed[i] = 0
    pt = dict(fixed); pt.update({i: 1 for i in Z})
    return pt
def value(terms, pt, coords):
    tot = 0
    for c, fac in terms:
        v = c
        for i in coords:
            v = MUL[v][fac[i][pt[i]]]
            if not v: break
        tot ^= v
    return tot

print("U1")
random.seed(1); cases = 0; exc = 0
for trial in range(4000):
    r = random.randint(2, 7); M = random.randint(1, 6)
    kind = trial % 4
    terms = []
    for _ in range(M):
        if kind == 0: fac = [(random.randrange(4), random.randrange(4)) for _ in range(r)]
        elif kind == 1: fac = [random.choice(((0, 1), (1, 0), (1, 1))) for _ in range(r)]          # literals
        elif kind == 2: fac = [(1, random.randint(1, 3)) if random.random() < 0.6 else random.choice(((0, 1), (1, 0))) for _ in range(r)]
        else: fac = [(0, 1) if random.random() < 0.7 else (1, 1) for _ in range(r)]                # monomials
        terms.append((random.randint(1, 3), fac))
    coords = list(range(r)); T = table(clean(terms, coords), coords)
    if not any(T): continue
    pt = solve(terms, coords)
    assert value(clean(terms, coords), pt, coords) != 0
    cases += 1
print(f"  {cases} nonzero sums (r <= 7, M <= 6; four kinds of unary factors): the procedure's point is always a nonzero")

print("U2 / U3")
def rank3(M):
    M = [row[:] for row in M]; rk = 0
    if not M: return 0
    for c in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][c] % 3), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; inv = M[rk][c] % 3
        M[rk] = [(v * inv) % 3 for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % 3: f = M[i][c]; M[i] = [(v - f * u) % 3 for v, u in zip(M[i], M[rk])]
        rk += 1
    return rk
random.seed(2); cases = 0; worst = 0.0; tdist = {}
for trial in range(700):
    r = random.randint(3, 9); rows = random.randint(1, 6)
    dens = random.choice((0.3, 0.6, 1.0))
    C = [[random.randrange(1, 3) if random.random() < dens else 0 for _ in range(r)] for _ in range(rows)]
    R, U, V = [], [], []
    grew = True
    while grew:
        grew = False
        for q in range(rows):
            if q in R: continue
            free = [c for c in range(r) if c not in U and c not in V]
            for i, j in itertools.permutations(free, 2):
                RR = R + [q]
                if rank3([[C[a][c] for c in U + [i]] for a in RR]) == len(RR) and \
                   rank3([[C[a][c] for c in V + [j]] for a in RR]) == len(RR):
                    R, U, V = RR, U + [i], V + [j]; grew = True; break
            if grew: break
    t = len(R); tdist[t] = tdist.get(t, 0) + 1
    fixedc = U + V; freec = [c for c in range(r) if c not in fixedc]
    groups = {}
    for x in range(1 << r):
        key = (tuple(sum(C[a][c] * ((x >> c) & 1) for c in range(r)) % 3 for a in R), tuple((x >> c) & 1 for c in fixedc))
        groups.setdefault(key, []).append(x)
    for key, xs in groups.items():
        for q in range(rows):
            if q in R: continue
            vals = {x: sum(C[q][c] * ((x >> c) & 1) for c in range(r)) % 3 for x in xs}
            ok = len(set(vals.values())) == 1 or any(
                all(len({vals[x] for x in xs if (x >> c) & 1 == bit}) <= 1 for bit in (0, 1)) for c in freec)
            assert ok, "a row depends on more than one free bit"
    # U3: a random signed gate on these rows
    tests = [(random.randrange(3), random.random() < 0.5) for _ in range(rows)]     # (value, equality?)
    cnt = sum(1 for x in range(1 << r) if all(
        ((sum(C[a][c] * ((x >> c) & 1) for c in range(r)) % 3) == tests[a][0]) == tests[a][1] for a in range(rows)))
    bound = (sqrt(3) / 2) ** t
    assert cnt / (1 << r) <= bound + 1e-12
    if t: worst = max(worst, (cnt / (1 << r)) / bound)
    cases += 1
print(f"  {cases} random matrices (r <= 9, <= 6 rows), sizes t found {dict(sorted(tdist.items()))}: with the forms of R and the bits "
      f"on U, V fixed every other row depends on at most one free bit; gate density <= (sqrt3/2)^t (largest ratio {worst:.3f})")
