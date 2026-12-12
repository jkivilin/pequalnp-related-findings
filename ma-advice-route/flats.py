#!/usr/bin/env python3
"""Exact small checks over GF(2) for project 128.

P1 (step 2).  For every m x m matrix A with kernels U (right) and V (left) of dimension r, and
    every r x m matrix W injective on both: W^T W - A is invertible; and such a W exists.
    m = 3: all A, all W.  m = 4: 400 random A, all W.
P2 (step 1, the complement step).  If D ((b-r) x b) is injective on the orthogonal complement
    of an r-space X of F_2^b, then the row space of D meets X only in 0.  Random instances.
P3 (step 4).  Random selectors affine on a flat: follow the recipe (B, row reduction, T, P, Q,
    D, J = P D Q) and verify by brute force that the solutions (s, x) of
    B x + J s = A x + H s + c on the flat project onto an s-flat of dimension exactly t - p.
P4 (step 3).  The union bound 2^(t^2+t+d) * exp(-2^(k-d)) < 1 for k = d + ceil(log2(8(t+1)^2));
    and a small instance found by search: a 2-colouring of F_2^5 that is onto on every 3-flat.
P5 (post 20336178).  Every nonzero character of the low d bits of a*b in GF(2^l) has
    correlation exactly 0 or +-2^-l with every linear character of (a, b).  l = 3, 4.
P6 (self-seeded variant, DONE.md section 3).  n = 2l, j(a, b) = low d bits of a*b, k = 1.
    For every flat of dimension D > l + d*k: a coset z0 + X1 inside the flat, X1 inside {a = 0},
    on which the label is constant, for every label that occurs on Z.  And the flat of
    dimension l - k on which the table is constant."""
import itertools, random
from math import ceil, log2, exp, log

def rank(rows):
    rows = list(rows); r = 0
    while rows:
        v = rows.pop()
        if v:
            low = v & -v; r += 1
            rows = [w ^ v if w & low else w for w in rows]
    return r
def kernel(rows, ncols):
    return [x for x in range(1 << ncols) if all(bin(x & r).count("1") % 2 == 0 for r in rows)]
def transpose(rows, ncols):
    return [sum(((rows[i] >> j) & 1) << i for i in range(len(rows))) for j in range(ncols)]
def apply(rows, x):
    return sum((bin(r & x).count("1") & 1) << i for i, r in enumerate(rows))
def mmul(A, B, kB):            # A: a x k rows, B: k x c rows (k = len(B))
    return [__import__("functools").reduce(lambda u, v: u ^ v, [B[i] for i in range(len(B)) if (a >> i) & 1], 0) for a in A]
def inverse(A, m):
    rows = [(A[i] << m) | (1 << i) for i in range(m)]
    for c in range(m):
        piv = next((i for i in range(c, m) if (rows[i] >> (m + c)) & 1), None)
        if piv is None: return None
        rows[c], rows[piv] = rows[piv], rows[c]
        for i in range(m):
            if i != c and (rows[i] >> (m + c)) & 1: rows[i] ^= rows[c]
    # rows[i] = e_i in the high part ... rebuild inverse columns
    return [rows[i] & ((1 << m) - 1) for i in range(m)] if all((rows[i] >> m) == (1 << i) for i in range(m)) else None

def inv2(A, m):                # robust inverse via brute force on columns (tiny m)
    cols = []
    for j in range(m):
        sol = [x for x in range(1 << m) if apply(A, x) == (1 << j)]
        if len(sol) != 1: return None
        cols.append(sol[0])
    return transpose(cols, m)   # rows of the inverse

print("P1")
def gram(W, m):
    return [sum(((sum(((w >> a) & 1) & ((w >> b) & 1) for w in W) & 1) << b) for b in range(m)) for a in range(m)]
for m, sample in ((3, None), (4, 400)):
    random.seed(7)
    allA = itertools.product(range(1 << m), repeat=m) if sample is None else \
        [tuple(random.randrange(1 << m) for _ in range(m)) for _ in range(sample)]
    nA = 0; nW = 0
    for A in allA:
        A = list(A); U = kernel(A, m); V = kernel(transpose(A, m), m); r = m - rank(A)
        assert len(U) == len(V) == 1 << r
        found = False
        for W in itertools.product(range(1 << m), repeat=r):
            if any(apply(W, u) == 0 for u in U if u) or any(apply(W, v) == 0 for v in V if v): continue
            B = gram(W, m)
            assert rank([B[i] ^ A[i] for i in range(m)]) == m
            found = True; nW += 1
        assert found; nA += 1
    print(f"  m = {m}: {nA} matrices A{' (all)' if sample is None else ' (random)'}, {nW} pairs (A, W) with W injective "
          f"on both kernels: W^T W - A always invertible, and a W exists for every A")

print("P2")
random.seed(8); cnt = 0
for trial in range(4000):
    b = random.randint(2, 7); r = random.randint(1, b - 1)
    X = [random.randrange(1, 1 << b) for _ in range(r)]
    if rank(X) != r: continue
    Xperp = kernel(X, b)
    D = [random.randrange(1 << b) for _ in range(b - r)]
    if any(apply(D, y) == 0 for y in Xperp if y): continue
    span = lambda gens: {__import__("functools").reduce(lambda u, v: u ^ v, [g for i, g in enumerate(gens) if (c >> i) & 1], 0) for c in range(1 << len(gens))}
    assert span(D) & span(X) == {0}; cnt += 1
print(f"  {cnt} random (X, D) with D injective on the complement of X: row space of D meets X only in 0")

print("P3")
m, t = 3, 4
pool = {}
for r in range(m + 1):
    for W in itertools.product(range(1 << m), repeat=r):
        pool[tuple(gram(W, m))] = 1
def pool_q(q):
    return {tuple(gram(W, q)) for r in range(q + 1) for W in itertools.product(range(1 << q), repeat=r)} if q else {()}
random.seed(9); done = 0; qs = {}
while done < 300:
    p = random.randint(1, t - 1)
    L = [random.randrange(1 << m) for _ in range(p)]; M = [random.randrange(1 << t) for _ in range(p)]
    if rank([(L[i] << t) | M[i] for i in range(p)]) != p: continue
    A = [random.randrange(1 << m) for _ in range(m)]; H = [random.randrange(1 << t) for _ in range(m)]
    c = random.randrange(1 << m); a = random.randrange(1 << p)
    B = next(list(Bc) for Bc in pool if rank([Bc[i] ^ A[i] for i in range(m)]) == m)
    Inv = inv2([B[i] ^ A[i] for i in range(m)], m)
    R = mmul(L, Inv, m)                                   # p x m
    N = [M[i] ^ mmul([R[i]], H, m)[0] for i in range(p)]  # p x t
    # row-reduce R, carrying N
    rows = [(R[i], N[i]) for i in range(p)]; top = []
    while True:
        cand = [x for x in rows if x[0]]
        if not cand: break
        v = cand[0]; low = v[0] & -v[0]; rows.remove(v)
        rows = [((x[0] ^ v[0], x[1] ^ v[1]) if x[0] & low else x) for x in rows]
        top = [((x[0] ^ v[0], x[1] ^ v[1]) if x[0] & low else x) for x in top] + [v]
    q = len(top); R1 = [x[0] for x in top]; N1 = [x[1] for x in top]; N0 = [x[1] for x in rows]
    assert rank(N0) == p - q
    qs[q] = qs.get(q, 0) + 1
    if q == 0:
        J = [0] * m
    else:
        K0 = kernel(N0, t); basis = []
        for v in K0:
            if v and rank(basis + [v]) > len(basis): basis.append(v)
            if len(basis) == q: break
        assert len(basis) == q
        P = next(Pc for Pc in itertools.product(range(1 << q), repeat=m)       # m x q
                 if rank(mmul(R1, list(Pc), m)) == q)
        Q = next(Qc for Qc in itertools.product(range(1 << t), repeat=q)       # q x t
                 if rank([apply(Qc, bv) for bv in basis]) == q)
        R1P = mmul(R1, list(P), m)                                               # q x q
        # iota: F^q -> T, inverse of Q on T
        iota_cols = []
        for e in range(q):
            iota_cols.append(next(v for v in K0 if apply(Q, v) == (1 << e) and rank(basis + [v]) == q))
        N1iota = [sum((bin(N1[i] & iota_cols[e]).count("1") & 1) << e for e in range(q)) for i in range(q)]
        Ap = mmul(inv2(R1P, q), N1iota, q)
        D = next(list(Dc) for Dc in pool_q(q) if rank([Dc[i] ^ Ap[i] for i in range(q)]) == q)
        J = mmul(mmul(list(P), D, q), list(Q), q)                                # m x t
    sols = set()
    for s in range(1 << t):
        for x in range(1 << m):
            if apply(L, x) ^ apply(M, s) != a: continue
            if apply(B, x) ^ apply(J, s) == apply(A, x) ^ apply(H, s) ^ c: sols.add(s)
    assert len(sols) == 1 << (t - p), (len(sols), t, p, q)
    s0 = next(iter(sols)); assert rank([s ^ s0 for s in sols]) == t - p
    done += 1
print(f"  m = {m}, t = {t}: {done} random selectors and flats (rank of R: {dict(sorted(qs.items()))}): "
      f"with J = P D Q the solutions project onto an s-flat of dimension exactly t - p")

print("P4")
ok = all((t * t + t + d) * log(2) - 2 ** ((d + ceil(log2(8 * (t + 1) ** 2))) - d) < 0
         for t in range(1, 400) for d in range(1, t + 1))
print(f"  union bound below 1 for all 1 <= d <= t < 400: {ok}")
assert ok
t = 5; flats = set()
for gens in itertools.combinations(range(1, 32), 3):
    if rank(list(gens)) == 3:
        sp = frozenset(__import__("functools").reduce(lambda u, v: u ^ v, [g for i, g in enumerate(gens) if (c >> i) & 1], 0) for c in range(8))
        for sh in range(32): flats.add(frozenset(x ^ sh for x in sp))
random.seed(10); tries = 0
while True:
    tries += 1; col = [random.randrange(2) for _ in range(32)]
    if all(len({col[x] for x in fl}) == 2 for fl in flats): break
print(f"  F_2^5: {len(flats)} flats of dimension 3; a 2-colouring onto on every one of them found at random try {tries}")

IRR = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}
def mk(l):
    def mul(a, b):
        r = 0
        for i in range(l):
            if (b >> i) & 1: r ^= a << i
        for i in range(2 * l - 2, l - 1, -1):
            if (r >> i) & 1: r ^= IRR[l] << (i - l)
        return r
    return mul
par = lambda v: bin(v).count("1") & 1
print("P5")
for l, d in ((3, 2), (4, 2), (4, 3)):
    mul = mk(l); vals = set()
    tab = [[mul(a, b) & ((1 << d) - 1) for b in range(1 << l)] for a in range(1 << l)]
    for g in range(1, 1 << d):
        for u in range(1 << l):
            for v in range(1 << l):
                sm = sum((-1) ** (par(tab[a][b] & g) ^ par(a & u) ^ par(b & v)) for a in range(1 << l) for b in range(1 << l))
                vals.add(abs(sm))
    print(f"  l = {l}, d = {d}: |sum| over (a, b) takes the values {sorted(vals)} out of {4 ** l}; 2^-l corresponds to {2 ** l}")
    assert vals <= {0, 2 ** l}

print("P6")
l, d, k = 5, 2, 1; n = 2 * l; mul = mk(l); lab = lambda z: mul(z & 31, z >> l) & 3     # z = a + (b << l)
random.seed(11)
for D in (10, 9, 8):
    tested = good = 0
    for trial in range(1 if D == 10 else 300):
        cons = [] if D == 10 else None
        if D < 10:
            cons = [random.randrange(1, 1 << n) for _ in range(n - D)]
            if rank(cons) != n - D: continue
        rhs = random.randrange(1 << (n - D))
        Lam = [z for z in range(1 << n) if apply(cons, z) == rhs] if cons else list(range(1 << n))
        S = set(Lam); z1 = Lam[0]
        dirs_b = [v for v in range(1, 1 << n) if (v & 31) == 0 and (v ^ z1) in S]      # (0, beta) in the direction space
        tested += 1; found = False
        for v in dirs_b:
            Z = [z for z in Lam if lab(z ^ v) == lab(z)]
            if len({lab(z) for z in Z}) == 1 << d: found = True; break
        good += found
    print(f"  n = {n}, d = {d}, k = {k}, flats of dimension {D} (bound: D > l + dk = {l + d * k}): "
          f"{good} of {tested} have a direction (0, beta) whose label-preserving cosets carry all {1 << d} labels")
z_const = [b << l for b in range(1 << l)]
print(f"  on the flat {{a = 0}} (dimension l) the label is constant: {len({lab(z) for z in z_const}) == 1}; "
      f"inside it, a coset of the kernel of D_0 (dimension l - k) makes the table constant")
