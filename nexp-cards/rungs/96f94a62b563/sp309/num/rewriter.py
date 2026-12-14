#!/usr/bin/env python3
"""309: the rewriter for one triangular layer, on gate polynomials. Self-contained; run: python3 -I rewriter.py

Gates: G_i(u) = g_i(A u), u in F_2^(3n), A invertible, w = (x, y, z) = A u, and
  card family   : g_i = z_i + x_i*y_i + x_i*x_j(i)*x_k(i)
  general family: g_i = z_i + F_i(x, y), F_i a random polynomial of degree <= 3
optionally mixed by an invertible n x n matrix (gate t = sum of the g_i with M[t][i] = 1).
Algorithm (linear algebra only, on the coefficient lists of the gates):
  1. R  = common radical of the trilinear forms of the gates;
  2. Z' = vectors v of R with G(e+v)+G(e)+G(v)+G(0) = 0 for all gates G and unit vectors e;
  3. lam_t(v) = G_t(v) + G_t(0) on Z'; a dual family v_1..v_n in Z' with lam_t(v_j) = [t = j];
  4. a complement H; u = h + sum_j b_j v_j; Phi_t(h) = G_t(h).
Claim checked: C(u) = 1 (all gates 0) iff b_t = Phi_t(h) for all t. Polynomials are sets of monomials (bitmasks)."""
import random, sys

def pmul(p, q):
    r = set()
    for a in p:
        for b in q:
            r ^= {a | b}
    return r
def peval(p, u):
    return sum(1 for m in p if m & u == m) & 1
def nullspace(rows, nv):
    """basis of {v : <row, v> = 0 for all rows}; rows and vectors are bitmasks over nv variables"""
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in piv: r ^= piv[h]
            else: piv[h] = r; break
    # reduce
    hs = sorted(piv)
    for h in hs:
        for h2 in hs:
            if h2 != h and piv[h2] >> h & 1: piv[h2] ^= piv[h]
    free = [i for i in range(nv) if i not in piv]
    basis = []
    for f in free:
        v = 1 << f
        for h in hs:
            if piv[h] >> f & 1: v |= 1 << h
        basis.append(v)
    return basis
def rank(rows):
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in piv: r ^= piv[h]
            else: piv[h] = r; break
    return len(piv)
def rand_invertible(m, rng):
    while True:
        rows = [rng.getrandbits(m) for _ in range(m)]
        if rank(rows) == m: return rows

def build(n, rng, family, mix):
    m = 3 * n
    A = rand_invertible(m, rng)                    # row t of A = linear form of coordinate t of w = A u
    lin = [set(1 << p for p in range(m) if A[t] >> p & 1) for t in range(m)]
    X, Y, Z = lin[:n], lin[n:2 * n], lin[2 * n:]
    g = []
    for i in range(n):
        if family == "card":
            others = [t for t in range(n) if t != i]
            j, k = (rng.choice(others), rng.choice(others)) if others else (i, i)
            F = pmul(X[i], Y[i]) ^ pmul(pmul(X[i], X[j]), X[k])
        else:
            F = set()
            xy = X + Y
            for _ in range(3 * n):
                d = rng.randint(1, 3)
                t = {0}
                for f in rng.sample(xy, d): t = pmul(t, f)
                F ^= t
        g.append(set(Z[i]) ^ F)
    if mix:
        M = rand_invertible(n, rng)
        g2 = []
        for t in range(n):
            p = set()
            for i in range(n):
                if M[t] >> i & 1: p ^= g[i]
            g2.append(p)
        g = g2
    return m, A, g

def rewrite(m, G):
    n = len(G)
    # 1. radical of the trilinear forms: for each gate and each pair {q, r}: sum_p v_p [u_p u_q u_r in G] = 0
    rows = {}
    for t, p in enumerate(G):
        for mono in p:
            if bin(mono).count("1") == 3:
                idx = [i for i in range(m) if mono >> i & 1]
                for a in range(3):
                    key = (t, mono ^ (1 << idx[a]))
                    rows[key] = rows.get(key, 0) ^ (1 << idx[a])
    R = nullspace(list(rows.values()), m)
    # 2. second differences at 0 against unit vectors, linear on R
    cols = []                                       # for each basis vector of R: the vector of all beta values
    for v in R:
        col = []
        for p in G:
            g0, gv = peval(p, 0), peval(p, v)
            for q in range(m):
                e = 1 << q
                col.append(peval(p, e ^ v) ^ peval(p, e) ^ gv ^ g0)
        cols.append(col)
    nrows = len(cols[0]) if cols else 0
    eqs = [sum((cols[t][r] << t) for t in range(len(R))) for r in range(nrows)]
    comb = nullspace(eqs, len(R))
    Zp = []
    for c in comb:
        v = 0
        for t in range(len(R)):
            if c >> t & 1: v ^= R[t]
        Zp.append(v)
    # 3. lam on Z' and a dual family
    lam = [sum((peval(G[t], v) ^ peval(G[t], 0)) << t for t in range(n)) for v in Zp]   # lam[s] = bitmask over gates
    # Gaussian elimination on pairs (lam value, vector)
    pairs = list(zip(lam, Zp)); dual = {}
    for lv, v in pairs:
        while lv:
            h = lv.bit_length() - 1
            if h in dual: lv ^= dual[h][0]; v ^= dual[h][1]
            else: dual[h] = (lv, v); break
    if len(dual) < n: return None
    for h in sorted(dual):
        for h2 in sorted(dual):
            if h2 != h and dual[h2][0] >> h & 1:
                dual[h2] = (dual[h2][0] ^ dual[h][0], dual[h2][1] ^ dual[h][1])
    V = [dual[t][1] for t in range(n)]             # lam_t(V[j]) = [t == j]
    assert all(dual[t][0] == 1 << t for t in range(n))
    # 4. complement by unit vectors, and the coordinate change
    basis = list(V); H = []
    for q in range(m):
        if rank(basis + [1 << q]) > len(basis): basis.append(1 << q); H.append(1 << q)
    assert len(basis) == m
    return dict(R=len(R), Zp=len(Zp), V=V, H=H)

def coords(u, V, H):
    """u = sum a_t H[t] + sum b_j V[j]; returns (h, b) with h the H-part as a vector"""
    vecs = H + V
    piv = {}
    for idx, r in enumerate(vecs):
        tag = 1 << idx
        while r:
            hbit = r.bit_length() - 1
            if hbit in piv: r ^= piv[hbit][0]; tag ^= piv[hbit][1]
            else: piv[hbit] = (r, tag); break
    tag = 0; r = u
    while r:
        hbit = r.bit_length() - 1
        r ^= piv[hbit][0]; tag ^= piv[hbit][1]
    h = 0
    for t in range(len(H)):
        if tag >> t & 1: h ^= H[t]
    b = tag >> len(H)
    return h, b

def check(n, seed, family, mix, samples):
    rng = random.Random(seed)
    m, A, G = build(n, rng, family, mix)
    res = rewrite(m, G)
    if res is None: return (False, "lam not onto")
    V, H = res["V"], res["H"]
    pts = range(1 << m) if samples is None else [rng.getrandbits(m) for _ in range(samples)]
    acc = 0
    for u in pts:
        h, b = coords(u, V, H)
        phi = sum(peval(G[t], h) << t for t in range(len(G)))
        C = all(peval(p, u) == 0 for p in G)
        acc += C
        if C != (b == phi): return (False, "mismatch at %d" % u)
    return (True, "dim R = %d, dim Z' = %d, accepted %d of %d points, gate sizes %s" %
            (res["R"], res["Zp"], acc, len(pts), [len(p) for p in G]))

if __name__ == "__main__":
    ok = True
    for n, samples, seeds in ((2, None, 40), (3, None, 20), (4, None, 6), (5, 4000, 3), (6, 2000, 2)):
        for family in ("card", "general"):
            for mix in (False, True):
                good = 0; last = ""
                for seed in range(seeds):
                    r, msg = check(n, 1000 * n + seed, family, mix, samples)
                    good += r; last = msg
                    if not r: ok = False; print("FAIL", n, family, mix, seed, msg)
                print("n=%d %-7s mix=%-5s points=%s: %d/%d instances pass; last: %s" %
                      (n, family, mix, "all" if samples is None else samples, good, seeds, last))
                sys.stdout.flush()
    print("ALL PASS" if ok else "SOME FAIL")
