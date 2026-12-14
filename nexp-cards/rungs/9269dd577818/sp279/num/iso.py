#!/usr/bin/env python3
"""Project 279: common isotropic subspaces of tuples of alternating forms over F_2 (python3 -I iso.py).
A quadratic map G : F_2^N -> F_2^m is given by its polar map B(u, v) = G(u+v)+G(u)+G(v)+G(0), stored as
Bu[u] = list of N-bit masks? No: stored as a table pol[u][v] in F_2^m (m-bit ints), N <= 12.
max_iso(pol, N) = largest dimension of a subspace U with pol[u][v] = 0 for all u, v in U.
Families: trace-Gold maps G(x) = Tr_{E/F}(c x^(2^e+1)), E = F_(2^N), F = F_(2^m), m | N."""
import sys, itertools, random

def gf_tables(N):
    polys = {2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011,7:0b10000011,8:0b100011101,9:0b1000010001,
             10:0b10000001001,11:0b100000000101,12:0b1000001010011,15:0b1000000000000011}
    p = polys[N]; size = 1 << N
    exp = [0]*(2*size); log = [0]*size; x = 1
    for i in range(size-1):
        exp[i] = x; log[x] = i
        x <<= 1
        if x & size: x ^= p
    for i in range(size-1, 2*size): exp[i] = exp[i-(size-1)]
    assert len(set(exp[:size-1])) == size-1, "polynomial not primitive"
    def mul(a, b): return 0 if a == 0 or b == 0 else exp[log[a]+log[b]]
    def pw(a, e): return 0 if a == 0 else exp[(log[a]*e) % (size-1)]
    return mul, pw, exp, log

def trace_gold(N, m, c, e):
    """G(x) = Tr_{E/F}(c x^(2^e+1)) as a table of elements of the subfield F (N-bit ints lying in F)."""
    mul, pw, exp, log = gf_tables(N); q = 1 << m
    def tr(z):
        s = 0; y = z
        for _ in range(N//m):
            s ^= y; y = pw(y, q)
        return s
    return [tr(mul(c, pw(x, (1 << e)+1))) for x in range(1 << N)]

def polar(G, N):
    size = 1 << N
    return [[G[u ^ v] ^ G[u] ^ G[v] ^ G[0] for v in range(size)] for u in range(size)]

def max_iso(pol, N, cap=None):
    """Depth-first search over echelon-ordered bases; returns the largest isotropic dimension (up to cap)."""
    size = 1 << N; best = 0
    def rec(span, cand, dim):
        nonlocal best
        if dim > best: best = dim
        if cap is not None and best >= cap: return
        # candidates: vectors perpendicular to the span, not in it; canonical: larger than the last pivot choice
        while cand:
            v = cand.pop()
            if cap is not None and best >= cap: return
            new = [s ^ v for s in span]
            newspan = span + new; ns = set(newspan)
            nc = [w for w in cand if w not in ns and pol[v][w] == 0]
            rec(newspan, nc, dim+1)
    cand = [v for v in range(size-1, 0, -1)]
    rec([0], cand, 0)
    return best

if __name__ == "__main__":
    # k = 2 check: G(x) = x^3 on F_(2^m): no isotropic 2-space
    for m in (3, 4, 5, 6):
        G = trace_gold(m, m, 1, 1)
        print("APN check m=%d: max isotropic dim of x^3 =" % m, max_iso(polar(G, m), m))
    # k = 3: E = F_(q^2), G = Tr_{E/F}(c x^(2^e+1)); want max isotropic dim 2
    for m in (2, 3, 4, 5):
        N = 2*m
        if N > 10: break
        mul, pw, exp, log = gf_tables(N)
        res = {}
        for e in range(1, N):
            for ci in range(0, min((1 << N)-1, 3*((1 << m)+1))):   # c up to cubes and F^*: a few cosets suffice
                c = exp[ci]
                G = trace_gold(N, m, c, e)
                d = max_iso(polar(G, N), N, cap=4)
                res.setdefault(e, {}).setdefault(d, 0); res[e][d] += 1
        print("k=3 family, m=%d N=%d: e -> {max iso dim: count over c}:" % (m, N), res, flush=True)
