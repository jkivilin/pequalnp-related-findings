#!/usr/bin/env python3
"""Project 270 rung 18, card 78bdd03348b7 (self-contained; python3 -I clear.py).
The "clear" case of SCRAMBLED-QUADRATICS: the input is n quadratic polynomials Q'_1..Q'_n over F2 in 3n variables
with  Q'_j = sum_i M_ji * q_i(A u),  q_i(x,y,z) = z_i + x_i*y_i,  A an unknown invertible 3n x 3n matrix and M an
unknown invertible n x n mixing matrix (the common zero set is the accept set of C_A).  Deterministic polynomial
algorithm, no advice, no search over 2^n combinations:
  1. polar forms D_j of the Q'_j; R_j = radical of D_j; C_j = intersection over k of the D_k-orthogonal of R_j;
  2. refine the list [whole space] by intersecting with every R_j and C_j: the survivors are the n blocks
     (the block of i = common kernel of all alpha_k, beta_k with k != i);
  3. block i gives the 2-dimensional space of linear forms spanned by alpha_i, beta_i; pick a basis a_i, b_i;
  4. solve D_j = sum_i M_ji polar(a_i b_i) for M, unmix, and read off lambda'_i = (unmixed Q_i) + a_i b_i, a linear form.
Output: L(u) = (a_1..a_n, b_1..b_n, lambda'_1..lambda'_n) and T'(x,y,z) = (x, y, z + xy).
The script generates random instances, runs the algorithm, and checks that L is invertible and that
"all Q'_j(u) = 0" agrees with "last n coordinates of T'(L u) are 0" on accepted points and on random points."""
import random, sys
par = lambda x: bin(x).count("1") & 1
def rank_basis(vecs):
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return list(piv.values())
def nullspace(rows, N):
    """all v in F2^N with <r, v> = 0 for every r in rows; returns a basis."""
    rows = rank_basis(rows); piv = {}
    for r in rows: piv[r.bit_length() - 1] = r
    # reduce to reduced echelon form
    for h in sorted(piv):
        for h2 in piv:
            if h2 != h and piv[h2] >> h & 1: piv[h2] ^= piv[h]
    free = [c for c in range(N) if c not in piv]; out = []
    for f in free:
        v = 1 << f
        for h, r in piv.items():
            if r >> f & 1: v |= 1 << h
        out.append(v)
    return out
def inter(W1, W2, N): return nullspace(nullspace(W1, N) + nullspace(W2, N), N)
def polar(U, N):
    B = [0] * N
    for r in range(N):
        for c in range(r + 1, N):
            if U[r] >> c & 1: B[r] |= 1 << c; B[c] |= 1 << r
    return B
def qeval(U, u, N):
    s = 0
    for r in range(N):
        if u >> r & 1: s ^= par(U[r] & u)
    return s
def prod_forms(a, b, N):
    """upper triangular matrix of the polynomial a(u)*b(u) (diagonal = linear part)."""
    U = [0] * N
    for r in range(N):
        for c in range(r, N):
            if c == r: bit = (a >> r & 1) & (b >> r & 1)
            else: bit = ((a >> r & 1) & (b >> c & 1)) ^ ((a >> c & 1) & (b >> r & 1))
            if bit: U[r] |= 1 << c
    return U
def lin_to_U(l, N): return [(1 << r) if l >> r & 1 else 0 for r in range(N)]
def xorU(U, V): return [x ^ y for x, y in zip(U, V)]
def rand_invertible(N, rng):
    while True:
        rows = [rng.getrandbits(N) for _ in range(N)]
        if len(rank_basis(rows)) == N: return rows
def flat(B, N):
    v = 0
    for r in range(N): v |= B[r] << (r * N)
    return v
def solve(n, Qp):
    N = 3 * n
    D = [polar(U, N) for U in Qp]
    Rad = nullspace([row for B in D for row in B], N)
    assert len(Rad) == n, "common radical has the wrong dimension"
    R = [nullspace(B, N) for B in D]
    C = []
    for j in range(n):
        W = None
        for k in range(n):
            rows = []
            for u in R[j]:
                w = 0
                for r in range(N):
                    if u >> r & 1: w ^= D[k][r]
                rows.append(w)
            O = nullspace(rows, N)
            W = O if W is None else inter(W, O, N)
        C.append(W)
    blocks = [[1 << r for r in range(N)]]
    for j in range(n):
        new = []
        for W in blocks:
            for X in (R[j], C[j]):
                Y = inter(W, X, N)
                if len(Y) > n: new.append(Y)
        blocks = new
    assert len(blocks) == n and all(len(W) == n + 2 for W in blocks), "blocks not isolated"
    forms = []
    for i in range(n):
        others = rank_basis([v for k in range(n) if k != i for v in blocks[k]])
        ann = nullspace(others, N)
        assert len(ann) == 2
        forms.append((ann[0], ann[1]))
    PB = [polar(prod_forms(a, b, N), N) for a, b in forms]
    # solve D_j = sum_i M_ji PB_i by elimination on flattened matrices, tracking combinations
    basis = {}                                   # pivot -> (vector, combination mask over i)
    for i in range(n):
        v = flat(PB[i], N); comb = 1 << i
        while v:
            h = v.bit_length() - 1
            if h in basis: v ^= basis[h][0]; comb ^= basis[h][1]
            else: basis[h] = (v, comb); break
    M = []
    for j in range(n):
        v = flat(D[j], N); comb = 0
        while v:
            h = v.bit_length() - 1
            assert h in basis, "polar form outside the span"
            v ^= basis[h][0]; comb ^= basis[h][1]
        M.append(comb)                           # row j: bit i = M_ji
    # invert M
    aug = [(M[j], 1 << j) for j in range(n)]; inv = [0] * n
    for col in range(n):
        p = next(r for r in range(col, n) if aug[r][0] >> col & 1)
        aug[col], aug[p] = aug[p], aug[col]
        for r in range(n):
            if r != col and aug[r][0] >> col & 1: aug[r] = (aug[r][0] ^ aug[col][0], aug[r][1] ^ aug[col][1])
    for i in range(n): inv[i] = aug[i][1]        # Q_i = sum_j inv_i[j] Q'_j
    lam = []
    for i in range(n):
        U = [0] * N
        for j in range(n):
            if inv[i] >> j & 1: U = xorU(U, Qp[j])
        U = xorU(U, prod_forms(forms[i][0], forms[i][1], N))
        l = 0
        for r in range(N):
            assert U[r] & ~(1 << r) == 0, "remainder is not linear"
            if U[r] >> r & 1: l |= 1 << r
        lam.append(l)
    return [f[0] for f in forms] + [f[1] for f in forms] + lam
def trial(n, rng):
    N = 3 * n
    A = rand_invertible(N, rng); Mx = rand_invertible(n, rng)
    Q = [xorU(lin_to_U(A[2 * n + i], N), prod_forms(A[i], A[n + i], N)) for i in range(n)]
    Qp = []
    for j in range(n):
        U = [0] * N
        for i in range(n):
            if Mx[j] >> i & 1: U = xorU(U, Q[i])
        Qp.append(U)
    L = solve(n, Qp)
    assert len(rank_basis(L)) == N, "L is not invertible"
    def accept(u): return all(qeval(U, u, N) == 0 for U in Qp)
    def via(u):
        v = [par(l & u) for l in L]
        return all((v[2 * n + i] ^ (v[i] & v[n + i])) == 0 for i in range(n))
    # accepted points: A^{-1}(x, y, xy); solve A u = target by elimination
    def solveA(target):
        rows = [(A[r], target >> r & 1) for r in range(N)]; piv = {}
        for v, b in rows:
            while v:
                h = v.bit_length() - 1
                if h in piv: v ^= piv[h][0]; b ^= piv[h][1]
                else: piv[h] = (v, b); break
        u = 0
        for h in sorted(piv):
            v, b = piv[h]; s = b ^ par(v & u & ((1 << h) - 1))
            if s: u |= 1 << h
        return u
    bad = 0
    for _ in range(200):
        x = rng.getrandbits(n); y = rng.getrandbits(n)
        u = solveA(x | (y << n) | ((x & y) << (2 * n)))
        if not (accept(u) and via(u)): bad += 1
    for _ in range(2000):
        u = rng.getrandbits(N)
        if accept(u) != via(u): bad += 1
    return bad
if __name__ == "__main__":
    rng = random.Random(5)
    for n in (2, 3, 4, 6, 8, 10):
        res = [trial(n, rng) for _ in range(5)]
        print(f"n = {n:2d} (3n = {3*n} variables): 5 random instances, disagreements on 200 accepted + 2000 random points each: {res}", flush=True)
