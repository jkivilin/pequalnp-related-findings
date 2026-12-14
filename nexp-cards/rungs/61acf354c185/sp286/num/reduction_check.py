#!/usr/bin/env python3
"""Project 286: numerical check of the reduction (PROOF.md, Claim 2 (a)) for n = 2 and n = 3 (python3 -I).
For every basis element g of W_n: the pulled-back function rho(g)(xi) = g(x_b = U_b(xi), y_b = V_b(xi),
z_b = T_b(xi) + U_b(xi) V_b(xi)) is an F_2-combination of the functions in Ax
(A + sum_j x_ij; x_ij (1 + A); x_ij (1 + A + x_i'j)). Functions are truth tables over all assignments xi.
Also checks rho(d_b) = T_b for every block."""
import sys, importlib.util
spec = importlib.util.spec_from_file_location("php", "/home/jussi/sources/pequalnp/side-project286_workdir/num/php.py")
php = importlib.util.module_from_spec(spec); spec.loader.exec_module(php)
def par(x): return bin(x).count("1") & 1
for N in (2, 3):
    names, blocks, pig = php.build(N); nv = len(names); m = N+1
    Wq = php.W_quadrics(names, blocks, pig)
    pts = range(1 << nv)
    def table(f): return sum(f(xi) << xi for xi in pts)
    idx = {nm: k for k, nm in enumerate(names)}
    bit = lambda xi, nm: (xi >> idx[nm]) & 1
    ax = []
    for p in pig: ax.append(table(lambda xi: par(p & xi)))
    for i in range(m):
        for j in range(N):
            ax.append(table(lambda xi: bit(xi, "x%d_%d" % (i, j)) & (1 ^ bit(xi, "A"))))
            for i2 in range(m):
                if i2 != i:
                    ax.append(table(lambda xi: bit(xi, "x%d_%d" % (i, j)) & (1 ^ bit(xi, "A") ^ bit(xi, "x%d_%d" % (i2, j)))))
    piv = {}
    for r in ax:
        while r:
            p = r & -r
            if p in piv: r ^= piv[p]
            else: piv[p] = r; break
    def in_span(r):
        while r:
            p = r & -r
            if p not in piv: return False
            r ^= piv[p]
        return True
    def phi(xi):
        a = 0
        for b, (T, U, V) in enumerate(blocks):
            t, u, v = par(T & xi), par(U & xi), par(V & xi)
            a |= u << (3*b) | v << (3*b+1) | (t ^ (u & v)) << (3*b+2)
        return a
    ph = [phi(xi) for xi in pts]
    def ev(g, a): return sum(1 for mon in g if a & mon == mon) & 1
    ok = all(in_span(sum(ev(g, ph[xi]) << xi for xi in pts)) for g in Wq)
    okd = all(all(((ph[xi] >> (3*b+2)) & 1) ^ (((ph[xi] >> (3*b)) & 1) & ((ph[xi] >> (3*b+1)) & 1)) == par(T & xi)
                  for xi in pts) for b, (T, U, V) in enumerate(blocks))
    print("n=%d: %d quantities, %d basis elements of W, %d axioms (rank %d): rho(g) in span(Ax) for all g: %s; rho(d_b) = T_b for all blocks: %s"
          % (N, nv, len(Wq), len(ax), len(piv), ok, okd), flush=True)
