#!/usr/bin/env python3
"""Project 279: diagonal candidates G(x_1..x_r) = sum_i theta_i x_i^(2^(e_i)+1), x_i in F = F_(2^m), values in F,
r = k - 1 (python3 -I diag.py M K). Prints the distribution of the largest common isotropic dimension (capped at k)
over all (theta_2..theta_r) up to the obvious scalings (theta_1 = 1), for e_i = 1 and a few mixed exponents."""
import sys, itertools, importlib.util
spec = importlib.util.spec_from_file_location("iso", "/home/jussi/sources/pequalnp/side-project279_workdir/num/iso.py")
iso = importlib.util.module_from_spec(spec); spec.loader.exec_module(iso)
m = int(sys.argv[1]); k = int(sys.argv[2]); r = k-1; N = r*m; q = 1 << m
mul, pw, exp, log = iso.gf_tables(m)
def table(thetas, es):
    G = [0]*(1 << N)
    for x in range(1 << N):
        s = 0
        for i in range(r):
            xi = (x >> (i*m)) & (q-1)
            s ^= mul(thetas[i], pw(xi, (1 << es[i])+1))
        G[x] = s
    return G
elists = [tuple([1]*r)] + ([tuple([1]+[2]*(r-1))] if m >= 3 else [])
for es in elists:
    dist = {}; good = []
    # theta_i up to cubes-type scaling: take representatives exp[0..] of all nonzero elements (small m)
    for th in itertools.product(range(1, q), repeat=r-1):
        thetas = (1,)+th
        d = iso.max_iso(iso.polar(table(thetas, es), N), N, cap=k)
        dist[d] = dist.get(d, 0)+1
        if d < k and len(good) < 3: good.append(thetas)
    print("m=%d k=%d N=%d exponents %s: {max iso dim (capped at k): count} %s examples below k: %s"
          % (m, k, N, es, dict(sorted(dist.items())), good), flush=True)
