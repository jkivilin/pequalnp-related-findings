#!/usr/bin/env python3
"""Project 279: tables for non-homogeneous candidates (python3 -I gen2.py FAMILY M R COUNT SEED) -> stdout for isoc.
FAMILY poly: G(x) = Tr_{E/F}(sum_{e in 1..3} c_e x^(2^e+1)), E = F_(q^R), random c_e (some zero).
FAMILY twist: G(x) = Tr_{E/F}(c x^3) + L(x)^3-type: Tr_{E/F}(c x^3) + (Tr_{E/F}(d x))^(2^e+1), values in F.
FAMILY rand: uniformly random quadratic map to m bits."""
import sys, random, importlib.util
spec = importlib.util.spec_from_file_location("iso", "/home/jussi/sources/pequalnp/side-project279_workdir/num/iso.py")
iso = importlib.util.module_from_spec(spec); spec.loader.exec_module(iso)
fam = sys.argv[1]; m = int(sys.argv[2]); R = int(sys.argv[3]); cnt = int(sys.argv[4]); random.seed(int(sys.argv[5]))
N = m*R; q = 1 << m; size = 1 << N
if fam != "rand":
    mul, pw, exp, log = iso.gf_tables(N)
    def tr(z):
        s = 0; y = z
        for _ in range(R): s ^= y; y = pw(y, q)
        return s
for it in range(cnt):
    if fam == "poly":
        cs = [random.randrange(size) if random.random() < 0.8 else 0 for _ in range(3)]
        if cs[0] == 0 and cs[1] == 0 and cs[2] == 0: cs[0] = 1
        G = [tr(mul(cs[0], pw(x, 3)) ^ mul(cs[1], pw(x, 5)) ^ mul(cs[2], pw(x, 9))) for x in range(size)]
        label = "poly_m%d_R%d_c=%d,%d,%d" % (m, R, cs[0], cs[1], cs[2])
    elif fam == "twist":
        c = random.randrange(1, size); d = random.randrange(1, size); e = random.choice([1, 2, 3])
        G = [tr(mul(c, pw(x, 3))) ^ pw(tr(mul(d, x)), (1 << e)+1) for x in range(size)]
        label = "twist_m%d_R%d_c=%d_d=%d_e=%d" % (m, R, c, d, e)
    else:
        # random quadratic: random coefficients on monomials x_i x_j (i <= j) per output bit
        coef = [[random.getrandbits(m) for j in range(N)] for i in range(N)]
        G = [0]*size
        for x in range(size):
            bits = [i for i in range(N) if (x >> i) & 1]; s = 0
            for a in range(len(bits)):
                for b in range(a, len(bits)): s ^= coef[bits[a]][bits[b]]
            G[x] = s
        label = "rand_m%d_N%d_%d" % (m, N, it)
    print(N, label); print(" ".join(map(str, G)))
