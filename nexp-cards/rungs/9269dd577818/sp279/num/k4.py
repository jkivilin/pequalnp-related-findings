#!/usr/bin/env python3
"""Project 279: k = 4 and 5 candidates G(x) = Tr_{E/F}(c x^(2^e+1)), E = F_(q^(k-1)) (python3 -I k4.py).
Prints, per (m, k, e), the distribution of the largest isotropic dimension over a sample of c."""
import sys, importlib.util, random
spec = importlib.util.spec_from_file_location("iso", "/home/jussi/sources/pequalnp/side-project279_workdir/num/iso.py")
iso = importlib.util.module_from_spec(spec); spec.loader.exec_module(iso)
random.seed(1)
for (m, k) in ((2, 4), (3, 4), (2, 5), (2, 6)):
    N = (k-1)*m
    mul, pw, exp, log = iso.gf_tables(N)
    for e in range(1, N//2+1):
        dist = {}
        cs = [exp[i] for i in (range((1 << N)-1) if N <= 6 else random.sample(range((1 << N)-1), 24))]
        for c in cs:
            G = iso.trace_gold(N, m, c, e)
            d = iso.max_iso(iso.polar(G, N), N, cap=k)
            dist[d] = dist.get(d, 0)+1
        print("m=%d k=%d N=%d e=%d: {max iso dim (capped at k): count}" % (m, k, N, e), dict(sorted(dist.items())), flush=True)
