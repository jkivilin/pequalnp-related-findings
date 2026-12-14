#!/usr/bin/env python3
"""Project 286: the pigeonhole family W_n for the closure-degree question (python3 -I php.py N [Dmax]).
Quantities: A and x_ij (i < N+1 pigeons, j < N holes). Each block b carries linear forms (T_b, U_b, V_b) in them:
  cover blocks  T = A,            U = x, V = x'            (two quantities per block)
  hole blocks   T = A + x_i'j,    U = x_ij [, V = x_i''j]  (no two pigeons in one hole)
Pigeon equations sum_j x_ij = A. U_space = image of the pigeon subspace; W = its annihilator in V.
Variables of block b: x_b = 3b, y_b = 3b+1, z_b = 3b+2; d = z + xy, t = d, u = d x = xz + xy, v = d y = yz + xy.
Checks: (1) zero set exactly G (no nonzero element of U_space has u <= t and v <= t in every block);
(2) closure cl_D for D = 3..Dmax (multipliers of degree <= D-2, Boolean reduction, keep degree <= 2, iterate)."""
import sys, itertools, time

def build(N):
    m = N+1
    names = ["A"] + ["x%d_%d" % (i, j) for i in range(m) for j in range(N)]
    idx = {nm: k for k, nm in enumerate(names)}
    X = lambda i, j: 1 << idx["x%d_%d" % (i, j)]
    A = 1
    blocks = []
    xs = [X(i, j) for i in range(m) for j in range(N)]
    for k in range(0, len(xs), 2):
        blocks.append((A, xs[k], xs[k+1] if k+1 < len(xs) else 0))
    for j in range(N):
        pairs = [(i, i2) for i in range(m) for i2 in range(m) if i < i2]
        byt = {}
        for (i, i2) in pairs: byt.setdefault(i2, []).append(i)       # T = A + x_{i2 j}, U ranges over i < i2
        for i2, lst in byt.items():
            for k in range(0, len(lst), 2):
                blocks.append((A ^ X(i2, j), X(lst[k], j), X(lst[k+1], j) if k+1 < len(lst) else 0))
    pig = [A ^ sum(X(i, j) for j in range(N)) for i in range(m)]
    return names, blocks, pig

def nullspace(rows, ncols):
    piv = {}
    for r in rows:
        for p, b in piv.items():
            if r & p: r ^= b
        if r:
            p = r & -r
            for k in list(piv):
                if piv[k] & p: piv[k] ^= r
            piv[p] = r
    free = [j for j in range(ncols) if (1 << j) not in piv]
    out = []
    for f in free:
        v = 1 << f
        for p, b in piv.items():
            if (b >> f) & 1: v |= p
        out.append(v)
    return out

def par(x): return bin(x).count("1") & 1

def U_basis(names, blocks, pig):
    nv = len(names)
    sub = nullspace(pig, nv)                       # the pigeon subspace
    vecs = []
    for xi in sub:
        v = 0
        for b, (T, U, V) in enumerate(blocks):
            v |= par(T & xi) << (3*b) | par(U & xi) << (3*b+1) | par(V & xi) << (3*b+2)
        vecs.append(v)
    return sub, vecs

def zero_set_ok(names, blocks, pig):
    sub, vecs = U_basis(names, blocks, pig)
    bad = 0
    for mask in range(1, 1 << len(sub)):
        xi = 0
        for k in range(len(sub)):
            if (mask >> k) & 1: xi ^= sub[k]
        tuv = [(par(T & xi), par(U & xi), par(V & xi)) for (T, U, V) in blocks]
        if any(tuv_b != (0, 0, 0) for tuv_b in tuv) and all(u <= t and v <= t for (t, u, v) in tuv):
            bad += 1
    return bad, len(sub)

def W_quadrics(names, blocks, pig):
    B = len(blocks)
    sub, vecs = U_basis(names, blocks, pig)
    ann = nullspace(vecs, 3*B)                     # coefficient vectors (c_b, a_b, e_b) on (t_b, u_b, v_b)
    out = []
    for c in ann:
        s = set()
        for b in range(B):
            x, y, z = 1 << (3*b), 1 << (3*b+1), 1 << (3*b+2)
            if (c >> (3*b)) & 1: s ^= {z, x | y}
            if (c >> (3*b+1)) & 1: s ^= {x | z, x | y}
            if (c >> (3*b+2)) & 1: s ^= {y | z, x | y}
        out.append(frozenset(s))
    return out

def closure(Wq, NV, D, verbose=True):
    mons = []
    for d in range(D, -1, -1):
        for cmb in itertools.combinations(range(NV), d): mons.append(sum(1 << i for i in cmb))
    index = {mm: k for k, mm in enumerate(mons)}
    nhigh = sum(1 for mm in mons if bin(mm).count("1") > 2)
    mults = [mm for mm in mons if bin(mm).count("1") <= D-2]
    W = list(Wq); dim = None; rounds = 0
    while True:
        rounds += 1; piv = {}
        for g in W:
            for mm in mults:
                acc = {}
                for t in g:
                    k = mm | t; acc[k] = acc.get(k, 0) ^ 1
                r = 0
                for k, c in acc.items():
                    if c: r ^= 1 << index[k]
                while r:
                    p = r & -r; b = piv.get(p)
                    if b is None: piv[p] = r; break
                    r ^= b
        quad = [r for p, r in piv.items() if p.bit_length()-1 >= nhigh]
        if verbose: print("    D=%d round %d: quadric dimension %d" % (D, rounds, len(quad)), flush=True)
        if dim is not None and len(quad) == dim: return dim, rounds
        dim = len(quad)
        W = []
        for r in quad:
            s = set()
            while r:
                low = r & -r; s.add(mons[low.bit_length()-1]); r ^= low
            W.append(frozenset(s))

if __name__ == "__main__":
    N = int(sys.argv[1]); Dmax = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    names, blocks, pig = build(N)
    B = len(blocks)
    bad, k = zero_set_ok(names, blocks, pig)
    Wq = W_quadrics(names, blocks, pig)
    print("N=%d: %d quantities, %d blocks (%d variables), dim V = %d, dim U = %d, dim W = %d; "
          "nonzero elements of U with u<=t, v<=t everywhere: %d (0 means zero set exactly G)"
          % (N, len(names), B, 3*B, 3*B, k, len(Wq), bad), flush=True)
    for D in range(3, Dmax+1):
        t0 = time.time()
        dim, rounds = closure(Wq, 3*B, D)
        print("  cl_%d(W): dimension %d of %d after %d rounds (%.0f s)%s" % (D, dim, 3*B, rounds, time.time()-t0,
              "  = V" if dim == 3*B else ""), flush=True)
        if dim == 3*B: break
