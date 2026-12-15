#!/usr/bin/env python3
"""Self-contained (python3 -I aligned.py). Card 27718ce34332 / e1e5d782adbc, aligned case.
K = GF(2^n) with an F2-basis B. A point is (x, y) in F2^n x F2^n; a multiplier a != 0 WORKS for it if
coords(a*X) * coords(a*Y) = coords(a*Z) bitwise, where X, Y, Z are the field elements with coordinates
x, y, x&y. count(x, y) = number of working a (a = 1 always works). We report the mean of count and the
fraction of points with count > thresholds, for: polynomial basis, random bases, and the type-I optimal
normal basis {g, g^2, ..., g^n} (g a primitive (n+1)-th root of unity; needs n+1 prime, 2 primitive mod n+1).
Claim checked: for the normal basis, count(x, y) >= 1 + #{k : x_k = y_k = 0}, with equality for generic points.
"""
import sys, random
import numpy as np
POLY = {2:0x7,3:0xb,4:0x13,5:0x25,6:0x43,7:0x83,8:0x11d,9:0x211,10:0x409,11:0x805,12:0x1053,18:0x40081}
def field(n):
    q = 1 << n; N = q - 1; P = POLY[n]
    exp = np.zeros(2 * N, dtype=np.int64); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= P
    assert len(set(exp[:N].tolist())) == N, "generator x is not primitive for n=%d" % n
    exp[N:] = exp[:N]
    log = np.zeros(q, dtype=np.int64); log[exp[:N]] = np.arange(N)
    return q, N, exp, log
def coord_tables(n, basis):
    """elt[c] = field element with coordinate vector c; crd[e] = coordinate vector of element e."""
    q = 1 << n
    elt = np.zeros(q, dtype=np.int64)
    for c in range(1, q):
        low = c & -c; k = low.bit_length() - 1
        elt[c] = elt[c ^ low] ^ basis[k]
    assert len(set(elt.tolist())) == q, "not a basis"
    crd = np.zeros(q, dtype=np.int64); crd[elt] = np.arange(q)
    return elt, crd
def counts(n, basis, pts, F):
    q, N, exp, log = F; elt, crd = coord_tables(n, basis)
    la = np.arange(N)                              # log of a
    out = []
    def mulall(E):                                 # coordinates of a*E for all a != 0
        return crd[exp[la + log[E]]] if E else np.zeros(N, dtype=np.int64)
    for (x, y) in pts:
        cx, cy, cz = mulall(int(elt[x])), mulall(int(elt[y])), mulall(int(elt[x & y]))
        out.append(int(np.count_nonzero((cx & cy) == cz)))
    return np.array(out)
def report(name, n, basis, F, rng, samples):
    q = 1 << n
    if q * q <= samples: pts = [(x, y) for x in range(q) for y in range(q)]; kind = "all"
    else: pts = [(rng.randrange(q), rng.randrange(q)) for _ in range(samples)]; kind = "sampled %d" % samples
    c = counts(n, basis, pts, F)
    zz = np.array([n - bin(x | y).count("1") for x, y in pts])
    print("%-22s n=%2d points=%-13s mean=%7.3f median=%5.1f max=%5d  P[count>n/8]=%.4f P[count>n]=%.4f P[count>n^2]=%.4f"
          % (name, n, kind, c.mean(), float(np.median(c)), c.max(), (c > n / 8).mean(), (c > n).mean(), (c > n * n).mean()), flush=True)
    return c, zz, pts
rng = random.Random(1)
for n in [4, 6, 8, 10, 12]:
    F = field(n); q, N, exp, log = F
    S = 65536 if n <= 8 else 4000
    report("polynomial basis", n, [int(exp[i]) for i in range(n)], F, rng, S)
    for t in range(2):
        while True:
            b = [rng.randrange(1, q) for _ in range(n)]
            try: coord_tables(n, b); break
            except AssertionError: pass
        report("random basis %d" % t, n, b, F, rng, S)
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        g = int(exp[N // p])                        # primitive p-th root of unity
        b = [int(exp[(N // p * k) % N]) for k in range(1, n + 1)]
        c, zz, pts = report("normal basis type I", n, b, F, rng, S)
        gen = [i for i, (x, y) in enumerate(pts) if x and y and x != y]
        ok_ge = bool(np.all(c >= 1 + zz)); eq = float(np.mean(c[gen] == 1 + zz[gen]))
        print("   claim count >= 1 + #{k: x_k=y_k=0}: %s; equality on points with x, y, x+y nonzero: %.4f; mean of 1+zeros: %.3f (n/4+1 = %.2f)"
              % (ok_ge, eq, (1 + zz).mean(), n / 4 + 1), flush=True)
