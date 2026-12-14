#!/usr/bin/env python3
"""Project 279: faster isotropic search with bit masks (python3 -I fast.py FAMILY M K [samples]).
FAMILY: trace  G(x) = Tr_{E/F}(c x^3), E = F_(q^(k-1))
        diag   G(x_1..x_r) = sum theta_i x_i^3 over F = F_q
        mix    G(x, z_1..) = Tr_{F_(q^2)/F}(c x^3) + sum theta_i z_i^3   (k - 1 = 2 + number of z)
Prints {largest isotropic dimension (capped at k): count} over the sampled parameters, and examples below k."""
import sys, random, itertools, importlib.util
spec = importlib.util.spec_from_file_location("iso", "/home/jussi/sources/pequalnp/side-project279_workdir/num/iso.py")
iso = importlib.util.module_from_spec(spec); spec.loader.exec_module(iso)

def max_iso_fast(G, N, cap):
    size = 1 << N; g0 = G[0]
    perp = [0]*size
    for v in range(1, size):
        gv = G[v]; b = 0
        for w in range(v+1, size):
            if G[v ^ w] ^ gv ^ G[w] ^ g0 == 0: b |= 1 << w
        perp[v] = b
    # perp[v] holds only w > v; symmetric closure
    full = [0]*size
    for v in range(1, size):
        b = perp[v]; full[v] |= b
        while b:
            low = b & -b; w = low.bit_length()-1; full[w] |= 1 << v; b ^= low
    best = 0
    def rec(span, cand, dim):
        nonlocal best
        if dim > best: best = dim
        if best >= cap: return
        while cand:
            low = cand & -cand; v = low.bit_length()-1; cand ^= low
            newspan = span + [s ^ v for s in span]
            nc = cand & full[v]
            for s in newspan: nc &= ~(1 << s)
            rec(newspan, nc, dim+1)
            if best >= cap: return
    rec([0], (1 << size)-2, 0)
    return best

if __name__ == "__main__":
    fam = sys.argv[1]; m = int(sys.argv[2]); k = int(sys.argv[3]); ns = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    random.seed(7); q = 1 << m; r = k-1; N = r*m; dist = {}; good = []
    if fam == "trace":
        mul, pw, exp, log = iso.gf_tables(N)
        params = [exp[i] for i in random.sample(range((1 << N)-1), ns)]
        mk = lambda c: iso.trace_gold(N, m, c, 1)
    else:
        mulF, pwF, expF, logF = iso.gf_tables(m)
        if fam == "diag":
            allp = list(itertools.product(range(1, q), repeat=r-1))
            params = allp if len(allp) <= ns else random.sample(allp, ns)
            def mk(th):
                th = (1,)+tuple(th); G = [0]*(1 << N)
                for x in range(1 << N):
                    s = 0
                    for i in range(r): s ^= mulF(th[i], pwF((x >> (i*m)) & (q-1), 3))
                    G[x] = s
                return G
        else:
            mulE, pwE, expE, logE = iso.gf_tables(2*m)
            # embed F into E: F^* = powers of g^(q+1); map E-subfield elements to F via a table
            g = expE[q+1]; sub = {0: 0}; y = 1
            for i in range(q-1): sub[y] = expF[i]; y = mulE(y, g)   # field isomorphism E-subfield -> F needs the
            # same minimal polynomial; instead keep values in E's subfield and do the F-arithmetic in E
            T = iso.trace_gold  # values lie in the subfield of E
            params = [(expE[random.randrange((1 << (2*m))-1)], tuple(expE[(q+1)*random.randrange(q-1)] for _ in range(r-2)))
                      for _ in range(ns)]
            def mk(p):
                c, th = p; G2 = iso.trace_gold(2*m, m, c, 1); G = [0]*(1 << N)
                # coordinates of z_i: elements of the subfield, enumerated as powers of g
                subl = [0]+[expE[(q+1)*i] for i in range(q-1)]
                for x in range(1 << N):
                    s = G2[x & ((1 << (2*m))-1)]
                    for i in range(r-2):
                        z = subl[(x >> (2*m+i*m)) & (q-1)]
                        s ^= mulE(th[i], pwE(z, 3))
                    G[x] = s
                return G
    for p in params:
        d = max_iso_fast(mk(p), N, k)
        dist[d] = dist.get(d, 0)+1
        if d < k and len(good) < 3: good.append(p)
        print("  ", p, d, flush=True)
    print("%s m=%d k=%d N=%d: {max iso dim (capped at k): count} %s examples below k: %s" % (fam, m, k, N, dict(sorted(dist.items())), good), flush=True)
