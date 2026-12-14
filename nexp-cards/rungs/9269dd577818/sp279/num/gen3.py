#!/usr/bin/env python3
"""Project 279: G(x) = pi(x^(2^e+1)) with pi a random F_2-linear map F_(2^N) -> F_2^m (python3 -I gen3.py N M COUNT SEED E)."""
import sys, random, importlib.util
spec = importlib.util.spec_from_file_location("iso", "/home/jussi/sources/pequalnp/side-project279_workdir/num/iso.py")
iso = importlib.util.module_from_spec(spec); spec.loader.exec_module(iso)
N = int(sys.argv[1]); m = int(sys.argv[2]); cnt = int(sys.argv[3]); random.seed(int(sys.argv[4])); e = int(sys.argv[5])
mul, pw, exp, log = iso.gf_tables(N); size = 1 << N
cube = [pw(x, (1 << e)+1) for x in range(size)]
for it in range(cnt):
    rows = [random.randrange(1, size) for _ in range(m)]     # pi(z)_i = parity(rows[i] & z)
    G = [sum(((bin(rows[i] & z).count("1")) & 1) << i for i in range(m)) for z in cube]
    print(N, "pi_N%d_m%d_e%d_rows=%s" % (N, m, e, "-".join(map(str, rows)))); print(" ".join(map(str, G)))
