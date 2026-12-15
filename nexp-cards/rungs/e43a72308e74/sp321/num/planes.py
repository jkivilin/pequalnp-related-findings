#!/usr/bin/env python3
"""Self-contained (python3 -I planes.py). Plane spectrum of the aligned image S = G in a basis B of K = GF(2^n).
A K-plane is the kernel of (X, Y, Z) -> c1 X + c2 Y + c3 Z. With letters (b_k,0,0), (0,b_k,0), (b_k,b_k,b_k):
  |S meet plane| = sum over lam in K of prod over k of (2 - t1 - t2 - t3),
  t1 = Tr(lam c1 b_k), t2 = Tr(lam c2 b_k), t3 = Tr(lam (c1+c2+c3) b_k).
(Fourier formula; lam = 0 gives 2^n.) We enumerate all projective (c1 : c2 : c1+c2+c3) and print the histogram
of the ratio |S meet plane| / 2^n, the planes with ratio >= 4, and the number of points of S lying in planes
of ratio >= R (sum of the plane counts, an upper bound for the union)."""
import sys, random
import numpy as np
POLY = {6: 0x43, 8: 0x11d, 10: 0x409}
def run(n, basis_name, B, exp, log, N, q):
    # trace bits: g[e] = bitmask over k of Tr(e * b_k)
    def tr(e):
        s = 0; x = e
        for _ in range(n):
            s ^= x; x = int(exp[(2 * log[x]) % N]) if x else 0
        return s & 1 if s in (0, 1) else None
    trv = np.zeros(q, dtype=np.int64)
    for e in range(1, q):
        t = tr(e); assert t is not None; trv[e] = t
    g = np.zeros(q, dtype=np.int64)
    for k, b in enumerate(B):
        prod = np.zeros(q, dtype=np.int64); prod[1:] = exp[(log[1:] + log[b]) % N]
        g |= trv[prod] << k
    pc = np.array([bin(i).count("1") for i in range(q)], dtype=np.int64)
    lam = np.arange(1, q); ll = log[lam]
    def plane_sum(e1, e2, e3):                      # arrays of field elements (per lam), 0 allowed
        p, r, s = g[e1], g[e2], g[e3]
        all3 = p & r & s; two = ((p & r) | (p & s) | (r & s)) & ~all3
        z = (q - 1) & ~(p | r | s)
        val = np.where(two == 0, (1 << pc[z]) * np.where(pc[all3] & 1, -1, 1), 0)
        return val
    mulc = lambda c: (exp[(ll + log[c]) % N] if c else np.zeros(q - 1, dtype=np.int64))
    ratios = []; labels = []
    zero = np.zeros(q - 1, dtype=np.int64)
    # (0:0:1), (0:1:d), (1:c:d)
    planes = [(0, 0, 1)] + [(0, 1, d) for d in range(q)] 
    for (c1, c2, c3) in planes:
        tot = q + int(plane_sum(mulc(c1), mulc(c2), mulc(c3)).sum()); ratios.append(tot / q); labels.append((c1, c2, c3))
    lamv = lam
    for c in range(q):
        e2 = mulc(c)
        # all d at once: matrix (d, lam)
        D = np.arange(q)[:, None]
        e3 = np.where(D == 0, 0, exp[(log[np.maximum(D, 1)] + ll[None, :]) % N])
        p = g[lamv][None, :]; r = g[e2][None, :]; s = g[e3]
        all3 = p & r & s; two = ((p & r) | (p & s) | (r & s)) & ~all3; z = (q - 1) & ~(p | r | s)
        val = np.where(two == 0, (1 << pc[z]) * np.where(pc[all3] & 1, -1, 1), 0).sum(axis=1)
        for d in range(q): ratios.append((q + int(val[d])) / q); labels.append((1, c, d))
    R = np.array(ratios); P = len(R)
    assert abs(R.sum() * q - (4**n - 1) * (q + 1) - P) < 1e-6 * 8**n, "incidence check failed"
    edges = [0, 0.5, 0.75, 1.25, 1.5, 2, 4, 8, 16, 64, 1e18]
    hist = [int(((R >= edges[i]) & (R < edges[i + 1])).sum()) for i in range(len(edges) - 1)]
    print("n=%d basis=%s planes=%d  ratio histogram by [0,.5,.75,1.25,1.5,2,4,8,16,64,inf): %s" % (n, basis_name, P, hist))
    top = np.argsort(-R)[:8]
    print("   top ratios:", [(labels[i], round(float(R[i]), 2)) for i in top], " (3/2)^n = %.1f" % 1.5 ** n)
    S = 4**n
    for thr in (2, 4, 8):
        m = R >= thr
        print("   planes with ratio >= %d: %d, holding in total %.4f of |S| (sum of counts); sum of (ratio-1)^2 over the OTHER planes / 2^n = %.3f"
              % (thr, int(m.sum()), float((R[m] * q).sum() / S), float(((R[~m] - 1) ** 2).sum() / q)), flush=True)
rng = random.Random(4)
for n in ([int(a) for a in sys.argv[1:]] or [6, 8]):
    q = 1 << n; N = q - 1; P_ = POLY[n]
    exp = np.zeros(N, dtype=np.int64); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= P_
    log = np.zeros(q, dtype=np.int64); log[exp] = np.arange(N)
    bases = [("polynomial", [int(exp[i]) for i in range(n)])]
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        bases.append(("normal", [int(exp[(N // p * k) % N]) for k in range(1, n + 1)]))
    def rk(vs):
        piv = {}
        for v in vs:
            while v:
                h = v.bit_length() - 1
                if h in piv: v ^= piv[h]
                else: piv[h] = v; break
        return len(piv)
    while True:
        b = [rng.randrange(1, q) for _ in range(n)]
        if rk(b) == n: bases.append(("random", b)); break
    for name, B in bases: run(n, name, B, exp, log, N, q)
