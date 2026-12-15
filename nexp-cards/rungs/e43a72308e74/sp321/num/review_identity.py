#!/usr/bin/env python3
"""Self-contained (python3 -I review_identity.py). Checks, for n = 3..7, two random bases and every t != 0:
R(t) = sum over u with u & M_t u = 0 of 2^(-|u|-|M_t u|)  equals  2^-n * sum over A of 2^dim(t B_(A^c) meet B_A)."""
import random
from fractions import Fraction
POLY = {3: 0xb, 4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83}
def gmul(a, b, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= POLY[n]
    return r
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
rng = random.Random(1); ok = True; pc = lambda x: bin(x).count("1")
for n in range(3, 8):
    q = 1 << n
    for trial in range(2):
        while True:
            B = [rng.randrange(1, q) for _ in range(n)]
            if rank(B) == n: break
        elt = [0] * q
        for c in range(1, q):
            low = c & -c; elt[c] = elt[c ^ low] ^ B[low.bit_length() - 1]
        crd = [0] * q
        for c in range(q): crd[elt[c]] = c
        for t in range(1, q):
            M = [crd[gmul(t, elt[u], n)] for u in range(q)]
            R = sum(Fraction(1, 2 ** (pc(u) + pc(M[u]))) for u in range(q) if u & M[u] == 0)
            tot = 0
            for A in range(q):
                cnt = sum(1 for u in range(q) if u & A == 0 and M[u] & ~A & (q - 1) == 0)   # u in B_(A^c), M u in B_A
                tot += cnt
            if R != Fraction(tot, q): ok = False; print("MISMATCH", n, t, R, Fraction(tot, q))
    print("n=%d checked" % n, flush=True)
print("ALL PASS" if ok else "FAIL")
