"""check.py: brute-force check of lev.c output for small n (definition of R, sum rule, s-form, (5/4)^n bound,
level totals D_j = C(n,j)(2^j - 2)).  Usage: python3 -I check.py n k prefix"""
import sys, struct
from fractions import Fraction as Fr
from math import comb

n, k, pre = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
f = (1 << n) | (1 << k) | 1
q = 1 << n
def mul(a, b):
    r = 0
    for i in range(n):
        if (b >> i) & 1:
            r ^= a << i
    for i in range(2 * n - 2, n - 1, -1):
        if (r >> i) & 1:
            r ^= f << (i - n)
    return r
inv = [0] * q
for a in range(1, q):
    for b in range(1, q):
        if mul(a, b) == 1:
            inv[a] = b
            break
pc = lambda v: bin(v).count("1")
data = open(pre + ".bin", "rb").read()
rec = 11
ok = True
tot = Fr(0)
for t in range(q):
    S, wmin, wt, wi = struct.unpack_from("<QBBB", data, rec * t)
    R = sum(Fr(1, 2 ** (pc(x) + pc(mul(t, x)))) for x in range(q) if x & mul(t, x) == 0)
    if t:
        if R != 1 + Fr(S, 2 ** n):
            ok = False; print("R mismatch", t)
        tot += R - 1
        if R > Fr(5, 4) ** n:
            ok = False; print("5/4 bound fails", t)
        if wi != pc(inv[t]) or wt != pc(t):
            ok = False; print("weight fields", t)
        wm = min([pc(x) + pc(mul(t, x)) for x in range(1, q) if x & mul(t, x) == 0 and mul(t, x)], default=255)
        if wm != wmin:
            ok = False; print("wmin", t, wm, wmin)
    if t != 1:
        r = inv[1 ^ t]
        P = sum(Fr(1, 2 ** pc(s)) for s in range(q) if mul(r, s) & ~s == 0)
        if P != R:
            ok = False; print("s-form", t)
if tot != 2 ** n - 2 * Fr(3, 2) ** n + 1:
    ok = False; print("sum rule")
for line in open(pre + ".lev"):
    p = line.split()
    if p[0].isdigit():
        j, D = int(p[0]), int(p[1])
        if D != (comb(n, j) * (2 ** j - 2) if j >= 2 else 0):
            ok = False; print("D_j", j, D)
print("n", n, "k", k, "ALL PASS" if ok else "FAIL")
