#!/usr/bin/env python3
"""python3 -I structured.py: M2/2^n = sum_{t != 0} R(t)^2 / 2^n and the largest R(t) (t != 0, 1) for structured bases
(adversarial test of conjecture C2). Needs bin/rt. Bases: subfield tensor bases {gamma^i theta^j : i < m, j < n/m}
(gamma a primitive element of the subfield GF(2^m), theta = x primitive in K) for every proper divisor m of n,
and polynomial bases {alpha^i} of random primitive elements alpha."""
import os, subprocess, random
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
POLY = {12: 0x1053, 16: 0x1100b}
TMP = os.path.join(HERE, "tmp"); os.makedirs(TMP, exist_ok=True)
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
rng = random.Random(1616)
for n in [12, 16]:
    q = 1 << n; N = q - 1; exp = [0] * (2 * N); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= POLY[n]
    exp[N:] = exp[:N]
    bases = []
    for m in [d for d in range(1, n) if n % d == 0]:
        r = N // ((1 << m) - 1)                       # gamma = x^r generates GF(2^m)*
        B = [exp[(r * i + j) % N] for i in range(m) for j in range(n // m)]
        bases.append(("tensor m=%d" % m, B))
    for k in range(2):
        while True:
            e = rng.randrange(1, N)
            from math import gcd
            if gcd(e, N) == 1: break
        bases.append(("poly basis of x^%d" % e, [exp[(e * i) % N] for i in range(n)]))
    for name, B in bases:
        if rank(B) != n: print("n=%d %s: not a basis" % (n, name)); continue
        bf = os.path.join(TMP, "st_%d.txt" % n); open(bf, "w").write("\n".join("%x" % b for b in B) + "\n")
        out = subprocess.run([os.path.join(HERE, "bin", "rt"), str(n), hex(POLY[n]), bf], capture_output=True, text=True, check=True).stdout
        S = [int(l.split()[1]) for l in out.split("\n") if l.strip()]
        M2 = Fraction(sum(s * s for s in S[1:]), 16 ** n * q)
        mx = max(S[2:]) / 4 ** n
        cT = lambda T: sum(1 for s in S[2:] if s >= T * 4 ** n)
        print("n=%d %-20s M2/2^n = %.4f  max R = %.3f  #t with R >= 4: %d, >= n: %d" % (n, name, float(M2), mx, cT(4), cT(n)), flush=True)
