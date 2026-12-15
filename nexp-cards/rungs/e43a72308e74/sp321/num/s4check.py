#!/usr/bin/env python3
"""python3 -I s4check.py [nmax]: exact check of the plane-variance identities (NOTES.md L10), aligned case.
Needs bin/spec (spec.c). For every image S of G (any letters):
  (V)  sum over all K-planes P of (|S meet P| - q)^2 = q (sum_{s in S*} N(s) - (q - 1)^2).
Aligned case (three equal bases, letter-line coordinates), heavy planes A_j = 0, L(t) = #{u : u & M_t u = 0}:
  (H)  sum over the other planes of (|S meet P| - q)^2
         = q N_off + 3 q sum_{t != 0} (L(t) - 1)^2 + 2 q (q - 1)^2 - 3 (3^n - q)^2,
       N_off = sum of N(s) over the points of S with A1, A2, A3 all nonzero.
N is counted directly; L(t) directly; plane counts from bin/spec. n = 4..nmax (default 8), polynomial + random basis."""
import sys, os, random, subprocess
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
POLY = {4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83, 8: 0x11d, 9: 0x211}
TMP = os.path.join(HERE, "tmp"); os.makedirs(TMP, exist_ok=True)
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
rng = random.Random(44)
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
for n in range(4, nmax + 1):
    q = 1 << n; N = q - 1; exp = [0] * (2 * N); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= POLY[n]
    exp[N:] = exp[:N]; log = [0] * q
    for i in range(N): log[exp[i]] = i
    mul = lambda a, b: exp[log[a] + log[b]] if (a and b) else 0
    tr = [0] * q
    for e in range(1, q):
        t = 0; x = e
        for _ in range(n): t ^= x; x = mul(x, x)
        tr[e] = t
    while True:
        rb = [rng.randrange(1, q) for _ in range(n)]
        if rank(rb) == n: break
    for name, B in [("polynomial", [exp[i] for i in range(n)]), ("random", rb)]:
        elt = [0] * q
        for c in range(1, q):
            low = c & -c; elt[c] = elt[c ^ low] ^ B[low.bit_length() - 1]
        crd = [0] * q
        for c in range(q): crd[elt[c]] = c
        # trace-dual basis: dual[k] with Tr(dual[k] b_l) = [k = l]
        dual = []
        for k in range(n):
            d = next(e for e in range(1, q) if all(tr[mul(e, B[l])] == (l == k) for l in range(n)))
            dual.append(d)
        W = []
        for k in range(n): W += [dual[k], dual[k] << n, dual[k] << 2 * n]
        df = os.path.join(TMP, "s4dual.txt"); of = os.path.join(TMP, "s4spec.bin")
        open(df, "w").write("\n".join("%x" % w for w in W) + "\n")
        subprocess.run([os.path.join(HERE, "bin", "spec"), str(n), hex(POLY[n]), df, of], check=True)
        b = np.fromfile(of, dtype=np.int64) + q; os.remove(of)
        # heavy planes: (1:0:0), (0:1:0), (0:0:1) -> indices 0, q*q, q*q+q
        heavy_idx = [0, q * q, q * q + q]
        assert all(b[i] == 3 ** n for i in heavy_idx)
        var_all = int(((b - q) ** 2).sum()); var_off = var_all - 3 * (3 ** n - q) ** 2
        # N directly; M[a][u] = coordinates of a * e(u)
        M = np.array([[crd[mul(a, elt[u])] for u in range(q)] for a in range(1, q)], dtype=np.int64)
        I = [(i1, i2, i3) for i1 in range(q) for i2 in range(q) if not (i1 & i2) for i3 in range(q) if not (i3 & (i1 | i2))]
        I = np.array(I, dtype=np.int64)
        A1, A2, A3 = M[:, I[:, 0]], M[:, I[:, 1]], M[:, I[:, 2]]
        Nv = (((A1 & A2) == 0) & ((A1 & A3) == 0) & ((A2 & A3) == 0)).sum(axis=0)
        nz = I.any(axis=1); Ntot = int(Nv[nz].sum())
        off = (I[:, 0] != 0) & (I[:, 1] != 0) & (I[:, 2] != 0); Noff = int(Nv[off].sum())
        L = [sum(1 for u in range(q) if not (u & M[t - 1][u])) for t in range(1, q)]
        V = var_all == q * (Ntot - (q - 1) ** 2)
        H = var_off == q * Noff + 3 * q * sum((x - 1) ** 2 for x in L) + 2 * q * (q - 1) ** 2 - 3 * (3 ** n - q) ** 2
        print("n=%d %-10s: (V) %s (H) %s ; var_off/8^n = %.4f, q N_off/8^n = %.4f, 3q sum(L-1)^2/8^n = %.4f, N_off/#off = %.4f"
              % (n, name, V, H, var_off / 8 ** n, q * Noff / 8 ** n, 3 * q * sum((x - 1) ** 2 for x in L) / 8 ** n, Noff / int(off.sum())), flush=True)
        assert V and H
print("ALL PASS")
