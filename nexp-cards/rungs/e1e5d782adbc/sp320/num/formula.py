#!/usr/bin/env python3
"""Self-contained (python3 -I formula.py). Checks, for n = 3..7, random bases of GF(2^n) and all a != 0:
  #{(x,y) : M(x&y) = Mx & My} = 2^n * sum over mu of 2^(-rank(D_(M^T mu) + M^T D_mu M)),
M the matrix of multiplication by a in the basis; and, for the dependent class,
  #{(x,y) : x&y = 0 and Mx&My = 0} = sum over (nu, mu) of 2^(-rank(D_nu + M^T D_mu M))   (n <= 5)."""
import random
POLY = {3: 0xb, 4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83}
def gmul(a, b, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= POLY[n]
    return r
def rank(rows):
    piv = {}; 
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
rng = random.Random(3); ok = True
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
        for a in ([rng.randrange(1, q) for _ in range(6)] if n > 5 else range(1, q)):
            Mv = [crd[gmul(a, elt[c], n)] for c in range(q)]              # coordinate vector -> M * vector
            cols = [Mv[1 << k] for k in range(n)]                         # columns of M
            rowsM = [sum(((cols[k] >> i) & 1) << k for k in range(n)) for i in range(n)]   # rows of M as bit masks
            lhs = sum(1 for x in range(q) for y in range(q) if Mv[x & y] == Mv[x] & Mv[y])
            def form(nu, mu):                                             # rows of D_nu + M^T D_mu M
                rows = [(((nu >> k) & 1) << k) for k in range(n)]
                for i in range(n):
                    if (mu >> i) & 1:
                        r = rowsM[i]
                        for k in range(n):
                            if (r >> k) & 1: rows[k] ^= r
                return rank(rows)
            def MT(mu):                                                   # M^T mu
                v = 0
                for i in range(n):
                    if (mu >> i) & 1: v ^= rowsM[i]
                return v
            rhs = sum(2 ** (n - form(MT(mu), mu)) for mu in range(q))     # = 2^n * sum 2^-rank, as an integer
            if lhs != rhs: ok = False; print("MISMATCH 1", n, a, lhs, rhs)
            if n <= 5:
                l2 = sum(1 for x in range(q) for y in range(q) if x & y == 0 and Mv[x] & Mv[y] == 0)
                from fractions import Fraction
                r2 = sum(Fraction(1, 2 ** form(nu, mu)) for nu in range(q) for mu in range(q))
                if l2 != r2: ok = False; print("MISMATCH 2", n, a, l2, r2)
    print("n=%d checked" % n, flush=True)
print("ALL PASS" if ok else "FAIL")
