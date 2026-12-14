#!/usr/bin/env python3
"""309: more two-layer instances (same test as two_layer.py; self-contained). Run: python3 -I two_layer_more.py
S_r = {(x,y,z) : z_i = (x_i + r_i(z)) y_i}. Question: is there an n-dimensional subspace containing no nonzero
difference of two points of S_r (then S_r is a graph over linear coordinates)?"""
import itertools
def accept_set(n, rfun):
    S = []
    for u in range(1 << (3 * n)):
        x = u & ((1 << n) - 1); y = (u >> n) & ((1 << n) - 1); z = u >> (2 * n)
        if z == ((x ^ rfun(z)) & y): S.append(u)
    return S
def search(n, S):
    m = 3 * n
    D = set(a ^ b for a, b in itertools.combinations(S, 2))
    free = [v for v in range(1, 1 << m) if v not in D]
    def extend(span, dim, start):
        if dim == n: return sorted(span)
        for idx in range(start, len(free)):
            v = free[idx]
            if v in span: continue
            new = {s ^ v for s in span}
            if any(t in D for t in new): continue
            got = extend(span | new, dim + 1, idx + 1)
            if got: return got
        return None
    return extend({0}, 0, 0), len(D), len(free)
def bit(z, i): return (z >> i) & 1
cases = [
 ("n=2  r1 = z1*z2, r2 = 0",                 2, lambda z: bit(z,0) & bit(z,1)),
 ("n=2  r1 = (1+z1)(1+z2), r2 = 0",           2, lambda z: (1 ^ bit(z,0)) & (1 ^ bit(z,1))),
 ("n=2  r1 = z2, r2 = z1 (linear)",           2, lambda z: bit(z,1) | (bit(z,0) << 1)),
 ("n=2  r1 = z1*z2, r2 = z1*z2",              2, lambda z: (bit(z,0) & bit(z,1)) * 3),
 ("n=3  r1 = z2*z3, r2 = r3 = 0",             3, lambda z: bit(z,1) & bit(z,2)),
 ("n=3  r1 = z1*z2, r2 = r3 = 0",             3, lambda z: bit(z,0) & bit(z,1)),
 ("n=3  r1 = (1+z1)(1+z2), r2 = r3 = 0",      3, lambda z: (1 ^ bit(z,0)) & (1 ^ bit(z,1))),
 ("n=3  r_i = z_i*z_(i+1) (cyclic)",          3, lambda z: (bit(z,0)&bit(z,1)) | ((bit(z,1)&bit(z,2)) << 1) | ((bit(z,2)&bit(z,0)) << 2)),
 ("n=4  two copies of r1 = (1+z1)(1+z2)",     4, lambda z: ((1 ^ bit(z,0)) & (1 ^ bit(z,1))) | (((1 ^ bit(z,2)) & (1 ^ bit(z,3))) << 2)),
 ("n=4  r1 = (1+z1)(1+z2), others 0",         4, lambda z: (1 ^ bit(z,0)) & (1 ^ bit(z,1))),
]
for name, n, rf in cases:
    S = accept_set(n, rf)
    assert len(S) == 4 ** n, (name, len(S))
    sub, nd, nf = search(n, S)
    print("%-42s |S| = %4d  differences %4d of %4d  free %4d  linear graph coordinates: %s" %
          (name, len(S), nd, (1 << (3 * n)) - 1, nf, "yes" if sub else "NONE"), flush=True)
