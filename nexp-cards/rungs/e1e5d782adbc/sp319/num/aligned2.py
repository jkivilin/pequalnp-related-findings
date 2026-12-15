#!/usr/bin/env python3
"""Self-contained (python3 -I aligned2.py). As aligned.py, but split by the class of the point (x, y):
 dep   : X, Y, Z = x&y linearly dependent over F2 (x = 0, y = 0, x = y, x&y = 0, x&y = x, x&y = y);
 indep : the rest.  A fraction < 7 (3/4)^n of all points is dep.
Reports mean count per class, the contribution of each class to the overall mean, and tails for indep."""
import random
import numpy as np
POLY = {4:0x13,6:0x43,8:0x11d,10:0x409,12:0x1053,14:0x4443,16:0x1100b,18:0x40081}
def field(n):
    q = 1 << n; N = q - 1; P = POLY[n]
    exp = np.zeros(2 * N, dtype=np.int64); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= P
    assert len(set(exp[:N].tolist())) == N, "x not primitive for n=%d" % n
    exp[N:] = exp[:N]
    log = np.zeros(q, dtype=np.int64); log[exp[:N]] = np.arange(N)
    return q, N, exp, log
def coord_tables(n, basis):
    q = 1 << n; elt = np.zeros(q, dtype=np.int64)
    for c in range(1, q):
        low = c & -c; elt[c] = elt[c ^ low] ^ basis[low.bit_length() - 1]
    if len(set(elt.tolist())) != q: raise ValueError
    crd = np.zeros(q, dtype=np.int64); crd[elt] = np.arange(q)
    return elt, crd
def count(x, y, n, F, T):
    q, N, exp, log = F; elt, crd = T; la = np.arange(N)
    def mulall(E): return crd[exp[la + log[E]]] if E else np.zeros(N, dtype=np.int64)
    return int(np.count_nonzero((mulall(int(elt[x])) & mulall(int(elt[y]))) == mulall(int(elt[x & y]))))
def dep(x, y): z = x & y; return x == 0 or y == 0 or x == y or z == 0 or z == x or z == y
rng = random.Random(7)
print("basis                  n  class  points  mean_count  share_of_overall_mean | indep: median  P[c>n/8] P[c>n] P[c>2n] P[c>n^2] max")
for n in [8, 10, 12, 14, 16, 18]:
    F = field(n); q, N, exp, log = F
    bases = [("polynomial", [int(exp[i]) for i in range(n)])]
    while len(bases) < 2:
        b = [rng.randrange(1, q) for _ in range(n)]
        try: coord_tables(n, b); bases.append(("random", b))
        except ValueError: pass
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        bases.append(("normal type I", [int(exp[(N // p * k) % N]) for k in range(1, n + 1)]))
    S = 3000 if n <= 12 else (1200 if n <= 16 else 500)
    for name, b in bases:
        T = coord_tables(n, b)
        ind = []; 
        while len(ind) < S:
            x, y = rng.randrange(q), rng.randrange(q)
            if not dep(x, y): ind.append(count(x, y, n, F, T))
        ind = np.array(ind)
        dp = []
        while len(dp) < 300:                     # sample the dependent class directly: x&y = 0 pattern and its two twins
            m = rng.randrange(q); s = rng.randrange(q); x, y = m & s, m & ~s & (q - 1)      # x&y = 0
            r = rng.randrange(3)
            if r == 1: y = x | y                 # x&y = x
            if r == 2: x, y = x | y, y           # x&y = y
            if x and y and x != y: dp.append(count(x, y, n, F, T))
        dp = np.array(dp); fdep = 3 * 0.75 ** n
        print("%-20s %3d  indep %6d  %9.3f  %9.3f | %5.1f  %.4f  %.4f  %.4f  %.4f  %d" % (name, n, len(ind), ind.mean(), ind.mean() * (1 - fdep),
              float(np.median(ind)), (ind > n / 8).mean(), (ind > n).mean(), (ind > 2 * n).mean(), (ind > n * n).mean(), ind.max()), flush=True)
        print("%-20s %3d  dep   %6d  %9.1f  %9.3f | (1.5^n = %.1f, class mass about 3*(3/4)^n = %.5f)" % (name, n, len(dp), dp.mean(), dp.mean() * fdep, 1.5 ** n, fdep), flush=True)
