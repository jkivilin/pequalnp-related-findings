#!/usr/bin/env python3
"""Project 174, addendum 2 (post 20343309): the linear-algebra lemma and the selector, tested
exhaustively on small cases.  Everything over F_2 with bitmasks; the Vandermonde step over
GF(2^t).

Z1  The algorithm: for random and planted linear families A(u) (k rows, c columns, parameter
    dimension d, rank bound D) it returns a space of dimension <= D d that contains the
    column space of every member of rank <= D (checked against enumeration of all u), and
    the parameter subspace it keeps contains every such u.  Internal claims are asserted:
    dim W_i = dim V_i - dim V_(i-1); at most D indices i have a form of W_i nonzero at a
    low-rank u; the solved forms vanish at every low-rank u.
Z2  Tightness: a family whose low-rank members' column spaces span exactly D d dimensions.
Z3  The selector: payload A(1,z) r + b(1,z); y outside the returned space plus the offsets;
    exact value of sum over z of Pr_r[A r + b = y], against 1/2; needs k > (h+1)^2."""
import itertools, random
random.seed(1741)

# ---------- F_2 linear algebra on bitmask vectors ----------
def reduce_basis(vecs):
    basis = []
    for v in vecs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return basis
def in_span(basis, v):
    for b in basis: v = min(v, v ^ b)
    return v == 0
def rank(vecs): return len(reduce_basis(vecs))
def nullspace_functionals(vecs, k):
    """basis of {phi in F_2^k : <phi, v> = 0 for all v in vecs}"""
    rows = reduce_basis(vecs); piv = {}
    for rw in rows:
        for c, b in piv.items():
            if (rw >> c) & 1: rw ^= b
        c = rw.bit_length() - 1; piv = {cc: (bb ^ rw if (bb >> c) & 1 else bb) for cc, bb in piv.items()}; piv[c] = rw
    out = []
    for f in range(k):
        if f in piv: continue
        x = 1 << f
        for c, b in piv.items():
            if (b >> f) & 1: x |= 1 << c
        out.append(x)
    return out
dot = lambda a, b: bin(a & b).count("1") & 1

# ---------- GF(2^t) ----------
IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}
class GF:
    def __init__(self, t): self.t = t; self.poly = IRR[t]; self.q = 1 << t
    def mul(self, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> self.t: a ^= self.poly
        return r
    def inv(self, a):
        r = 1
        for _ in range(self.q - 2): r = self.mul(r, a)
        return r
    def pw(self, a, e):
        r = 1
        for _ in range(e): r = self.mul(r, a)
        return r
def K_nullvector(rows, nvar, F):
    """a nonzero solution of rows . x = 0 over GF(2^t); rows are lists of field elements"""
    rows = [r[:] for r in rows]; piv = []; r0 = 0
    for c in range(nvar):
        p = next((i for i in range(r0, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[r0], rows[p] = rows[p], rows[r0]; iv = F.inv(rows[r0][c]); rows[r0] = [F.mul(iv, x) for x in rows[r0]]
        for i in range(len(rows)):
            if i != r0 and rows[i][c]:
                f = rows[i][c]; rows[i] = [x ^ F.mul(f, y) for x, y in zip(rows[i], rows[r0])]
        piv.append(c); r0 += 1
        if r0 == len(rows): break
    free = [c for c in range(nvar) if c not in piv]
    if not free: return None
    f = free[0]; x = [0] * nvar; x[f] = 1
    for i, c in enumerate(piv): x[c] = rows[i][f]
    return x

def col(C, i, u, d):                      # column i of A(u)
    v = 0
    for j in range(d):
        if (u >> j) & 1: v ^= C[i][j]
    return v
def algorithm(C, k, d, D, lowrank=None):
    ncol = len(C); U = [1 << j for j in range(d)]                    # basis of the kept parameter space
    t = 2
    while (1 << t) < ncol + 1: t += 1
    F = GF(t); a = list(range(1, ncol + 1))                           # distinct nonzero field elements
    while True:
        e = len(U); cu = [[col(C, i, b, d) for b in U] for i in range(ncol)]      # columns in U-coordinates
        V = []; dims = [0]; Wb = []
        for i in range(ncol):
            prevV = list(V); V = reduce_basis(V + cu[i]); dims.append(len(V))
            funcs = nullspace_functionals(prevV, k)
            forms = reduce_basis([sum(dot(phi, cu[i][l]) << l for l in range(e)) for phi in funcs])
            assert len(forms) == dims[-1] - dims[-2]                               # dim W_i = dim V_i - dim V_(i-1)
            Wb.append(forms)
        if lowrank is not None:
            for u in lowrank:
                assert in_span(reduce_basis(U), u)                                  # no low-rank parameter is lost
                x = coords(U, u)
                assert sum(1 for i in range(ncol) if any(dot(fm, x) for fm in Wb[i])) <= D
        if len(V) <= D * e: return V, U
        unknown = [(i, m) for i in range(ncol) for m in range(len(Wb[i]))]; assert len(unknown) > D * e
        rows = []
        for j in range(D):
            for l in range(e):
                rows.append([F.pw(a[i], j) if (Wb[i][m] >> l) & 1 else 0 for (i, m) in unknown])
        sol = K_nullvector(rows, len(unknown), F); assert sol is not None and any(sol)
        f = [[0] * e for _ in range(ncol)]
        for (i, m), g in zip(unknown, sol):
            for l in range(e):
                if (Wb[i][m] >> l) & 1: f[i][l] ^= g
        if lowrank is not None:
            for u in lowrank:
                x = coords(U, u)
                for i in range(ncol):
                    val = 0
                    for l in range(e):
                        if (x >> l) & 1: val ^= f[i][l]
                    assert val == 0                                                 # every solved form vanishes at low-rank u
        g = None
        for i in range(ncol):
            for bit in range(t):
                cand = sum(((f[i][l] >> bit) & 1) << l for l in range(e))
                if cand: g = cand; break
            if g: break
        assert g
        newU = []
        for x in nullspace_functionals([g], e):                                    # kernel of g inside U-coordinates
            v = 0
            for l in range(e):
                if (x >> l) & 1: v ^= U[l]
            newU.append(v)
        assert len(newU) == e - 1; U = newU
def coords(U, u):
    """coordinates of u in the basis U (u is in the span)"""
    e = len(U)
    for x in range(1 << e):
        v = 0
        for l in range(e):
            if (x >> l) & 1: v ^= U[l]
        if v == u: return x
    raise AssertionError
def truth(C, k, d, D):
    low = []; span = []
    for u in range(1 << d):
        cols = [col(C, i, u, d) for i in range(len(C))]
        if rank(cols) <= D: low.append(u); span = reduce_basis(span + cols)
    return low, span

print("Z1")
cnt = 0; restrict_steps = 0; maxgap = 0
for trial in range(400):
    k = random.randint(4, 9); d = random.randint(2, 5); ncol = random.randint(2, 6); D = random.randint(1, 2)
    mode = random.choice(("random", "planted", "sparse"))
    C = [[random.getrandbits(k) for _ in range(d)] for _ in range(ncol)]
    if mode == "sparse": C = [[x if random.random() < 0.5 else 0 for x in row] for row in C]
    if mode == "planted":                           # make a few parameters low-rank: their columns lie in a small space
        small = [random.getrandbits(k) for _ in range(D)]
        for j in random.sample(range(d), random.randint(1, d)):
            for i in range(ncol):
                C[i][j] = 0
                for s in small:
                    if random.random() < 0.5: C[i][j] ^= s
    low, span = truth(C, k, d, D)
    V, U = algorithm(C, k, d, D, lowrank=low)
    assert len(V) <= D * d and all(in_span(V, s) for s in span)
    restrict_steps += d - len(U); maxgap = max(maxgap, len(V) - len(span)); cnt += 1
print(f"  {cnt} families (k <= 9, d <= 5, up to 6 columns, D = 1, 2; random, sparse, planted): returned dimension <= D d, contains every low-rank column space; "
      f"all internal assertions hold; {restrict_steps} restriction steps in total; the returned space exceeds the true span by at most {maxgap} dimensions")
print("Z2")
for (D, d) in ((1, 3), (2, 3), (2, 4)):
    k = D * d + 2; ncol = D
    # A(u) = sum_j u_j B_j with B_j an embedding of F_2^D into the j-th block: member e_j has rank D, column space = block j
    C = [[1 << (j * D + i) for j in range(d)] for i in range(ncol)]
    low, span = truth(C, k, d, D); V, U = algorithm(C, k, d, D, lowrank=low)
    print(f"  D = {D}, d = {d}: true span of low-rank column spaces has dimension {len(span)} = D d = {D * d}; returned {len(V)}")
    assert len(span) == D * d and len(V) == D * d
print("Z3")
cnt = 0; worst = 0.0
for trial in range(60):
    h = random.choice((1, 2)); w = random.randint(3, 6); k = (h + 1) ** 2 + random.randint(1, 2); d = h + 1
    mode = random.choice(("random", "lowrank"))
    C = [[random.getrandbits(k) for _ in range(d)] for _ in range(w)]                # column i (tape bit i) as a linear map of (1, z)
    if mode == "lowrank":
        small = [random.getrandbits(k) for _ in range(h)]
        for i in range(w):
            for j in range(d):
                C[i][j] = 0
                for s in small:
                    if random.random() < 0.5: C[i][j] ^= s
    bvec = [random.getrandbits(k) for _ in range(d)]
    V, U = algorithm(C, k, d, h)
    S = reduce_basis(V + bvec); assert len(S) <= (h + 1) ** 2 < k
    y = next(y for y in range(1, 1 << k) if not in_span(S, y))
    total = 0.0
    for z in range(1 << h):
        u = 1 | (z << 1); cols = [col(C, i, u, d) for i in range(w)]; b = 0
        for j in range(d):
            if (u >> j) & 1: b ^= bvec[j]
        hits = 0
        for r in range(1 << w):
            v = b
            for i in range(w):
                if (r >> i) & 1: v ^= cols[i]
            hits += v == y
        pr = hits / (1 << w)
        if rank(cols) <= h: assert hits == 0
        else: assert pr <= 2.0 ** -(h + 1)
        total += pr
    assert total <= 0.5; worst = max(worst, total); cnt += 1
print(f"  {cnt} random affine samplers (h = 1, 2; k = (h+1)^2 + 1 or 2): a word outside the enlarged space is never produced by a low-rank z, has probability <= 2^(-h-1) for the others; "
      f"sum over z at most {worst:.3f} <= 1/2")
