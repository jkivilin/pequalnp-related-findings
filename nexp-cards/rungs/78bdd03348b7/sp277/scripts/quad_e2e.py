"""End-to-end test of T4: quadric gates W (zero set G) composed with a random invertible A;
closure in the scrambled coordinates, then the block recovery, then exhaustive comparison."""
import json, os, random, sys
from itertools import combinations
import f2, recover
from xlfast import Closure, gens_sets, W_from_U


def compose(quadric, A, N):
    """quadric: set of monomial masks in hidden coordinates v = A u. Returns set of masks in u."""
    out = set()
    for m in quadric:
        idx = [i for i in range(N) if (m >> i) & 1]
        if len(idx) == 0:
            out ^= {0}
        elif len(idx) == 1:
            out ^= {1 << k for k in range(N) if (A[idx[0]] >> k) & 1}
        else:
            r1, r2 = A[idx[0]], A[idx[1]]
            acc = {}
            for a in range(N):
                if (r1 >> a) & 1:
                    for b in range(N):
                        if (r2 >> b) & 1:
                            k = (1 << a) | (1 << b)
                            acc[k] = acc.get(k, 0) ^ 1
            out ^= {k for k, c in acc.items() if c}
    return out


def rec_from_quadrics(Vsets, n):
    N = 3 * n
    pairs = list(combinations(range(N), 2))
    pidx = {(1 << i) | (1 << j): k for k, (i, j) in enumerate(pairs)}
    V = []
    for s in Vsets:
        v = 0
        for m in s:
            c = bin(m).count("1")
            if c == 0:
                v ^= 1
            elif c == 1:
                v ^= 1 << (1 + m.bit_length() - 1)
            else:
                v ^= 1 << (1 + N + pidx[m])
        V.append(v)
    polars = [recover.polar_matrix(Q, N, pairs) for Q in V]
    C = recover.centralizer(polars, N)
    assert len(C) == n, len(C)
    blocks = recover.atoms(C, N)
    assert len(blocks) == n and all(len(b) == 3 for b in blocks)
    ex, ey, ez = [], [], []
    for B in blocks:
        pts = [p for p in recover.span_points(B) if all(recover.eval_quadric(Q, p, N, pairs) == 0 for Q in V)]
        assert len(pts) == 3
        p1, p2, p3 = sorted(pts)
        ex.append(p1); ey.append(p2); ez.append(p1 ^ p2 ^ p3)
    return f2.inverse(f2.transpose(ex + ey + ez, N))


rng = random.Random(42)
cases = []
G3 = gens_sets(3)
W3 = []
for v in [0o140, 0o410, 0o501, 0o604, 0o702]:
    s = set()
    for k in range(9):
        if (v >> k) & 1:
            s ^= G3[k]
    W3.append(s)
cases.append((3, W3, 4))
cases.append((4, W_from_U([[1, 6, 5, 5], [5, 5, 4, 7], [3, 3, 0, 4]], 4), 4))
cases.append((6, W_from_U([[0, 0, 4, 3, 7, 6], [1, 2, 6, 3, 1, 4], [6, 2, 0, 7, 1, 1], [7, 1, 2, 5, 5, 0], [6, 6, 2, 6, 4, 0]], 6), 5))
import tsys
for n, W, D in cases:
    N = 3 * n
    for trial in range(2):
        A = f2.rand_invertible(N, rng)
        Wp = [compose(w, A, N) for w in W]
        cl = Closure(n, D)
        dim, rounds = cl.run(Wp, N)
        assert dim == N, dim
        # rerun to fetch the closed space: closure returns only the dimension, so recompute and keep
        Wcur = [frozenset(w) for w in Wp]
        while True:
            piv = {}
            for g in Wcur:
                for m in cl.mults:
                    acc = {}
                    for t in g:
                        acc[m | t] = acc.get(m | t, 0) ^ 1
                    r = 0
                    for k, c in acc.items():
                        if c:
                            r ^= 1 << cl.index[k]
                    while r:
                        p = r & -r
                        b = piv.get(p)
                        if b is None:
                            piv[p] = r
                            break
                        r ^= b
            quad = [frozenset(cl.unpack(r)) for p, r in piv.items() if p.bit_length() - 1 >= cl.nhigh]
            if len(quad) == N:
                break
            Wcur = quad
        L = rec_from_quadrics(quad, n)
        oracle = lambda u: recover.in_graph(f2.matvec(A, u), n)
        gate_accept = lambda u: all(sum(1 for m in w if m & u == m) % 2 == 0 for w in Wp)
        ok = all(oracle(u) == recover.accepts_LT(L, u, n) == gate_accept(u) for u in range(1 << N)) if N <= 18 else None
        print(f"n={n} gates={len(W)} closure degree {D} rounds {rounds}: recovered (L,T') exact on all 2^{N} inputs: {ok}", flush=True)
        assert ok
