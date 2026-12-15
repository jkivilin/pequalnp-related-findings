#!/usr/bin/env python3
"""Self-contained (python3 -I s1_small.py CLASS n). Exact minimum hitting sets for small n.

V = F2^(3n), points v = X | Y << n | Z << 2n (X, Y, Z in F2^n; letter coordinates are the bits).
G = {(x, y, x&y)}. A set H hits an image S if H meets S outside 0.
Classes: SH (x, y, z + L(x, y)); TR (x, y + L1 x, z + L2 x + L3 y); AL diag(B, B, B);
K3 phi o diag(B, B, B) with phi in GL_3(GF(2^n)) (polynomial basis); FULL every D in GL(V).
Method: lazy ILP (scipy milp / HiGHS). Solve min |H| over the images collected so far, then ask an
exhaustive oracle for images avoiding H; add them; repeat. When the oracle finds none, the ILP optimum is
the exact minimum over the whole class (it is a lower bound on the collected images and feasible for all).
Exhaustive oracles here: enumeration (SH n <= 3, TR n = 2, AL, K3 n = 2) and, for FULL n = 2, a rank test
(an avoiding image exists iff some independent letter triple a, b, c outside H leaves a set
C1 = {d : d, d+a, d+b, d+c not in H} with span(C1, a, b, c) = V).
"""
import sys, itertools, time, random
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

POLY = {1: 0x3, 2: 0x7, 3: 0xb, 4: 0x13}


def gf_mul(a, b, n):
    P = POLY[n]; r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= P
    return r


def rank(vs):
    piv = {}
    for v in vs:
        v = int(v)
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)


def gl(n):
    """All invertible n x n matrices over F2 as tables x -> Bx (length 2^n)."""
    q = 1 << n; out = []
    for cols in itertools.product(range(1, q), repeat=n):
        if rank(cols) < n: continue
        t = np.zeros(q, dtype=np.int64)
        for x in range(q):
            v = 0
            for i in range(n):
                if x >> i & 1: v ^= cols[i]
            t[x] = v
        out.append(t)
    return out


def lin_tables(n_in, n_out):
    """All linear maps F2^n_in -> F2^n_out as value tables."""
    qi = 1 << n_in
    for cols in itertools.product(range(1 << n_out), repeat=n_in):
        t = np.zeros(qi, dtype=np.int64)
        for x in range(qi):
            v = 0
            for i in range(n_in):
                if x >> i & 1: v ^= cols[i]
            t[x] = v
        yield t


def base(n):
    q = 1 << n
    X = np.repeat(np.arange(q), q); Y = np.tile(np.arange(q), q)
    keep = (X | Y) != 0
    return X[keep], Y[keep]


def images_SH(n):
    X, Y = base(n); out = []
    for L in lin_tables(2 * n, n):
        Z = (X & Y) ^ L[X | (Y << n)]
        out.append(X | (Y << n) | (Z << (2 * n)))
    return np.array(out)


def images_TR(n):
    X, Y = base(n); out = []
    Ls = list(lin_tables(n, n))
    for L1 in Ls:
        Yp = Y ^ L1[X]
        for L2 in Ls:
            for L3 in Ls:
                Z = (X & Y) ^ L2[X] ^ L3[Y]
                out.append(X | (Yp << n) | (Z << (2 * n)))
    return np.array(out)


def images_AL(n):
    X, Y = base(n); out = []
    for B in gl(n):
        out.append(B[X] | (B[Y] << n) | (B[X & Y] << (2 * n)))
    return np.array(out)


def images_K3(n):
    q = 1 << n; X, Y = base(n)
    M = np.array([[gf_mul(a, b, n) for b in range(q)] for a in range(q)], dtype=np.int64)
    # phi up to a scalar (a scalar is absorbed into B): first nonzero entry of row 0 equal to 1
    rows = np.array([r for r in itertools.product(range(q), repeat=3) if any(r)], dtype=np.int64)
    first = np.array([r[np.flatnonzero(r)[0]] for r in rows])
    r0s = rows[first == 1]
    I0, I1, I2 = np.meshgrid(np.arange(len(r0s)), np.arange(len(rows)), np.arange(len(rows)), indexing="ij")
    R = np.stack([r0s[I0.ravel()], rows[I1.ravel()], rows[I2.ravel()]], axis=1)   # (N, 3, 3)
    mm = lambda a, b: M[a, b]
    det = (mm(R[:, 0, 0], mm(R[:, 1, 1], R[:, 2, 2]) ^ mm(R[:, 1, 2], R[:, 2, 1]))
           ^ mm(R[:, 0, 1], mm(R[:, 1, 0], R[:, 2, 2]) ^ mm(R[:, 1, 2], R[:, 2, 0]))
           ^ mm(R[:, 0, 2], mm(R[:, 1, 0], R[:, 2, 1]) ^ mm(R[:, 1, 1], R[:, 2, 0])))
    R = R[det != 0]; out = []
    for B in gl(n):
        U, W, Z = B[X], B[Y], B[X & Y]
        c = [M[R[:, i, 0][:, None], U[None, :]] ^ M[R[:, i, 1][:, None], W[None, :]]
             ^ M[R[:, i, 2][:, None], Z[None, :]] for i in range(3)]
        out.append(c[0] | (c[1] << n) | (c[2] << (2 * n)))
    return np.concatenate(out)


def dedupe(imgs):
    imgs = np.sort(imgs, axis=1)
    return np.unique(imgs, axis=0)


def solve(nv, cons):
    rows, cols = [], []
    for i, c in enumerate(cons):
        rows += [i] * len(c); cols += list(c)
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(cons), nv))
    res = milp(np.ones(nv), constraints=LinearConstraint(A, lb=1, ub=np.inf),
               integrality=np.ones(nv), bounds=Bounds(0, 1), options={"disp": False})
    assert res.status == 0, res.message
    h = np.flatnonzero(res.x > 0.5)
    lp = milp(np.ones(nv), constraints=LinearConstraint(A, lb=1, ub=np.inf), bounds=Bounds(0, 1))
    return h, lp.fun


def lazy_enumerated(n, imgs, rng):
    nv = 1 << (3 * n)
    cons = [imgs[i] for i in rng.sample(range(len(imgs)), min(50, len(imgs)))]
    while True:
        h, lp = solve(nv, cons)
        inH = np.zeros(nv, dtype=bool); inH[h] = True
        miss = np.flatnonzero(~inH[imgs].any(axis=1))
        if len(miss) == 0: return h, lp, len(cons)
        for i in rng.sample(list(miss), min(200, len(miss))): cons.append(imgs[i])


def avoid_full2(H, limit=300):
    """n = 2, FULL class: images (two letter triples) avoiding H; exhaustive."""
    n = 2; N = 1 << 6; inH = np.zeros(N, dtype=bool); inH[list(H)] = True; inH[0] = True
    free = [v for v in range(1, N) if not inH[v]]; d = np.arange(N); found = []
    for a, b, c in itertools.combinations(free, 3):
        if rank([a, b, c]) < 3: continue
        m = ~inH[d] & ~inH[d ^ a] & ~inH[d ^ b] & ~inH[d ^ c]
        C1 = list(np.flatnonzero(m))
        if rank([a, b, c] + C1) < 6: continue
        # pick d, e, f in C1 independent modulo span(a, b, c)
        sel = [a, b, c]
        for x in C1:
            if rank(sel + [x]) > len(sel): sel.append(int(x))
            if len(sel) == 6: break
        L = [(a, b, c), tuple(sel[3:])]
        pts = [p ^ r for p in (0,) + L[0] for r in (0,) + L[1]]
        found.append(np.array(sorted(p for p in pts if p)))
        if len(found) >= limit: break
    return found


def lazy_full2(rng):
    n = 2; nv = 1 << 6; cons = avoid_full2([], 50)
    while True:
        h, lp = solve(nv, cons)
        new = avoid_full2(h)
        if not new: return h, lp, len(cons)
        cons += new


def fmt(h, n):
    m = (1 << n) - 1
    return " ".join("(%d,%d,%d)" % (v & m, (v >> n) & m, v >> (2 * n)) for v in sorted(h))


if __name__ == "__main__":
    cls, n = sys.argv[1], int(sys.argv[2]); rng = random.Random(1); t0 = time.time()
    if cls == "FULL":
        assert n == 2
        h, lp, nc = lazy_full2(rng)
        print("FULL n=%d: exact min %d (LP bound on final constraints %.3f, %d constraints, %.1fs)"
              % (n, len(h), lp, nc, time.time() - t0))
    else:
        imgs = {"SH": images_SH, "TR": images_TR, "AL": images_AL, "K3": images_K3}[cls](n)
        imgs = dedupe(imgs)
        h, lp, nc = lazy_enumerated(n, imgs, rng)
        print("%s n=%d: %d distinct images; exact min %d (LP on final constraints %.3f, %d constraints, %.1fs)"
              % (cls, n, len(imgs), len(h), lp, nc, time.time() - t0))
    print("  optimal H (X,Y,Z as ints):", fmt(h, n))
