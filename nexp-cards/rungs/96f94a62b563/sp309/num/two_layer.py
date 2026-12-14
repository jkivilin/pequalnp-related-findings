#!/usr/bin/env python3
"""309: two triangular layers in opposite directions. Self-contained; run: python3 -I two_layer.py

Accept set S_r = {(x, y, z) in F_2^(3n) : z_i = (x_i + r_i(z)) * y_i for all i}, the preimage of the product graph
under the bijection (x, y, z) -> (x + r(z), y, z). |S_r| = 4^n.
A rewrite "linear L, then b -> b + Phi(a), accept iff b = 0" exists iff S_r meets every coset of some
n-dimensional subspace Zs exactly once, i.e. iff Zs contains no nonzero difference s + s' of two points of S_r.
n = 2: all 256 maps r : F_2^2 -> F_2^2, all n-dimensional subspaces (exhaustive search by backtracking).
n = 3: r = cyclic shift, r = a quadratic map, and 200 random r (exhaustive search for each)."""
import itertools, random

def accept_set(n, r):
    S = []
    for u in range(1 << (3 * n)):
        x = u & ((1 << n) - 1); y = (u >> n) & ((1 << n) - 1); z = u >> (2 * n)
        xr = x ^ r[z]
        if z == (xr & y): S.append(u)
    return S
def has_transversal_dir(n, S):
    m = 3 * n
    D = set()
    for a, b in itertools.combinations(S, 2): D.add(a ^ b)
    free = [v for v in range(1, 1 << m) if v not in D]
    # backtracking: build a subspace (as a set of its elements) of dimension n inside {0} + free
    def extend(span, dim, start):
        if dim == n: return True
        for idx in range(start, len(free)):
            v = free[idx]
            if v in span: continue
            new = {s ^ v for s in span}
            if any(t in D for t in new): continue
            if extend(span | new, dim + 1, idx + 1): return True
        return False
    return extend({0}, 0, 0), len(D), len(free)

if __name__ == "__main__":
    n = 2
    S0 = accept_set(n, [0] * 4)
    print("n=2, r = 0 (one layer): |S| =", len(S0), "transversal direction exists:", has_transversal_dir(n, S0)[0])
    bad = []
    for code in range(256):
        r = [(code >> (2 * z)) & 3 for z in range(4)]
        S = accept_set(n, r)
        assert len(S) == 16
        ok, nd, nf = has_transversal_dir(n, S)
        if not ok: bad.append((r, nd, nf))
    print("n=2: maps r with NO transversal direction: %d of 256" % len(bad))
    for r, nd, nf in bad[:6]:
        print("   r (values at z = 0,1,2,3, bit i = r_i):", r, "| nonzero differences:", nd, "| free vectors:", nf)
    n = 3
    shift = [((z << 1) | (z >> 2)) & 7 for z in range(8)]
    quad = [((z & 1) & ((z >> 1) & 1)) << 2 | (((z >> 1) & 1) & ((z >> 2) & 1)) | (((z >> 2) & 1) & (z & 1)) << 1
            for z in range(8)]
    for name, r in (("cyclic shift", shift), ("quadratic r_i = z_j z_k", quad)):
        S = accept_set(n, r); assert len(S) == 64
        ok, nd, nf = has_transversal_dir(n, S)
        print("n=3, r = %s: transversal direction exists: %s (nonzero differences %d of 511, free vectors %d)" %
              (name, ok, nd, nf))
    rng = random.Random(309); cnt = 0
    for _ in range(200):
        r = [rng.randrange(8) for _ in range(8)]
        S = accept_set(n, r); assert len(S) == 64
        if not has_transversal_dir(n, S)[0]: cnt += 1
    print("n=3: random maps r with NO transversal direction: %d of 200" % cnt)
