#!/usr/bin/env python3
"""python3 -I three_m2.py: three-bases family, pair plane A_i = t A_j: |S meet P| = 2^n R_ij(t) with
R_ij(t) = sum_u [u & M u = 0] 2^(-|u|-|M u|), M = coordinates in B_i of t * (element of B_j). Prints
M2 = sum_{t != 0} R_ij(t)^2 / 2^n, R_ij(1) and the largest R_ij(t), t != 0, for pairs of bases. Needs bin/rt2.
Checks the sum rule sum_{t in K} R_ij(t) = 2^(n+1) - (3/2)^n and R_ij(0) = (3/2)^n."""
import os, subprocess, random
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
POLY = {6: 0x43, 8: 0x11d, 10: 0x409, 12: 0x1053, 14: 0x4443, 16: 0x1100b}
TMP = os.path.join(HERE, "tmp"); os.makedirs(TMP, exist_ok=True)
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
rng = random.Random(333)
for n in [6, 8, 10, 12, 14, 16]:
    q = 1 << n; N = q - 1; exp = [0] * (2 * N); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= POLY[n]
    exp[N:] = exp[:N]
    def rb():
        while True:
            b = [rng.randrange(1, q) for _ in range(n)]
            if rank(b) == n: return b
    poly = [exp[i] for i in range(n)]
    pairs = [("random, random", rb(), rb()), ("random, random (b)", rb(), rb()), ("poly, random", poly, rb()),
             ("poly, poly reversed", poly, poly[::-1]), ("poly, x * poly", poly, [exp[i + 1] for i in range(n)])]
    if n == 6:   # 320 three.py optimum, bases as exponents [[6,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,4,62]]
        E = [[6, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 62]]
        Bs = [[exp[e] for e in b] for b in E]
        pairs += [("320 optimum (1,2)", Bs[0], Bs[1]), ("320 optimum (1,3)", Bs[0], Bs[2]), ("320 optimum (2,3)", Bs[1], Bs[2])]
    for name, Bi, Bj in pairs:
        fi = os.path.join(TMP, "t2i.txt"); fj = os.path.join(TMP, "t2j.txt")
        open(fi, "w").write("\n".join("%x" % b for b in Bi) + "\n"); open(fj, "w").write("\n".join("%x" % b for b in Bj) + "\n")
        out = subprocess.run([os.path.join(HERE, "bin", "rt2"), str(n), hex(POLY[n]), fj, fi], capture_output=True, text=True, check=True).stdout
        S = [int(l.split()[1]) for l in out.split("\n") if l.strip()]
        assert S[0] == 6 ** n and sum(S) == 4 ** n * 2 ** (n + 1) - 6 ** n * 1, "sum rule"
        M2 = Fraction(sum(s * s for s in S[1:]), 16 ** n * q)
        print("n=%2d %-20s M2/2^n = %.4f  R(1) = %.3f  max_{t != 0} R = %.3f" % (n, name, float(M2), S[1] / 4 ** n, max(S[1:]) / 4 ** n), flush=True)
