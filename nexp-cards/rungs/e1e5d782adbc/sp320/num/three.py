#!/usr/bin/env python3
"""Self-contained (python3 -I three.py [seconds_per_n]). The three-bases family for e1e5d782adbc.
K = GF(2^n); B_1, B_2, B_3 three F2-bases of K. S = {(A_1, A_2, A_3) in K^3 : A_c = sum of B_c[i] over i in I_c,
with I_1, I_2, I_3 pairwise disjoint subsets of [n]} is an invertible linear image of the product graph (letters
B_c[i] e_c). A multiplier a works for the point iff the coordinate supports of a A_c in B_c are pairwise
disjoint. Points are sampled with the uniform letter distribution (each index in I_1, I_2, I_3 or none), and
only F2-independent ones are kept (A_1, A_2, A_3 linearly independent over F2).
Hill-climb over (B_1, B_2, B_3) to maximise the mean number N of working multipliers; starts: three equal
bases (polynomial; type-I normal when it exists), three random bases, polynomial bases scaled by constants."""
import sys, random, time
import numpy as np
POLY = {6: 0x43, 8: 0x11d, 10: 0x409, 12: 0x1053}
def field(n):
    q = 1 << n; N = q - 1; P = POLY[n]
    exp = np.zeros(2 * N, dtype=np.int64); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= P
    exp[N:] = exp[:N]; log = np.zeros(q, dtype=np.int64); log[exp[:N]] = np.arange(N)
    return q, N, exp, log
def tables(n, basis):
    q = 1 << n; elt = np.zeros(q, dtype=np.int64)
    for c in range(1, q):
        low = c & -c; elt[c] = elt[c ^ low] ^ basis[low.bit_length() - 1]
    if len(np.unique(elt)) != q: return None
    crd = np.zeros(q, dtype=np.int64); crd[elt] = np.arange(q)
    return elt, crd
def sample(n, rng, k):
    pts = []
    while len(pts) < k:
        I = [0, 0, 0]
        for i in range(n):
            r = rng.randrange(4)
            if r < 3: I[r] |= 1 << i
        pts.append(I)
    return np.array(pts, dtype=np.int64)
def score(n, F, Ts, pts):
    q, N, exp, log = F; la = np.arange(N)[None, :]
    E = [Ts[c][0][pts[:, c]] for c in range(3)]                       # field elements A_c
    ok = (E[0] != 0) & (E[1] != 0) & (E[2] != 0) & (E[0] != E[1]) & (E[0] != E[2]) & (E[1] != E[2]) & ((E[0] ^ E[1] ^ E[2]) != 0)
    E = [e[ok] for e in E]
    C = [Ts[c][1][exp[la + log[E[c]][:, None]]] for c in range(3)]    # coordinates of a A_c in B_c, all a != 0
    good = ((C[0] & C[1]) == 0) & ((C[0] & C[2]) == 0) & ((C[1] & C[2]) == 0)
    cnt = good.sum(axis=1)
    return float(cnt.mean()), cnt
rng = random.Random(21); tl = float(sys.argv[1]) if len(sys.argv) > 1 else 600.0
for n in [6, 8, 10, 12]:
    F = field(n); q, N, exp, log = F
    pts = sample(n, rng, 400 if n <= 10 else 200)
    def rb():
        while True:
            b = [rng.randrange(1, q) for _ in range(n)]
            if tables(n, b) is not None: return b
    poly = [int(exp[i]) for i in range(n)]
    starts = [("3 x polynomial", [list(poly), list(poly), list(poly)])]
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        nb = [int(exp[(N // p * k) % N]) for k in range(1, n + 1)]
        starts.append(("3 x normal", [list(nb), list(nb), list(nb)]))
    starts.append(("3 random", [rb(), rb(), rb()]))
    starts.append(("3 random (b)", [rb(), rb(), rb()]))
    best = (0, None, "")
    for name, Bs in starts:
        t0 = time.time(); Ts = [tables(n, b) for b in Bs]; cur, cnt = score(n, F, Ts, pts); s0 = cur; steps = imp = 0
        while time.time() - t0 < tl / len(starts):
            c = rng.randrange(3); k = rng.randrange(n); b2 = list(Bs[c]); r = rng.random()
            if r < 0.6:
                l = rng.randrange(n)
                if l == k: continue
                b2[k] ^= b2[l]
            elif r < 0.8: b2[k] = int(exp[(log[b2[k]] + rng.randrange(1, N)) % N])     # multiply one basis element
            else: b2[k] = rng.randrange(1, q)
            T2 = tables(n, b2)
            if T2 is None: continue
            Ts2 = list(Ts); Ts2[c] = T2
            s2, c2 = score(n, F, Ts2, pts); steps += 1
            if s2 >= cur:
                if s2 > cur: imp += 1
                Bs[c] = b2; Ts = Ts2; cur = s2; cnt = c2
        print("n=%2d start=%-15s mean N on independent sample: %.3f -> %.3f (steps %d, improvements %d); max %d; P[N-1>=n]=%.3f P[N-1>=2n]=%.3f P[N-1>=n^2/4]=%.3f"
              % (n, name, s0, cur, steps, imp, int(cnt.max()), float((cnt - 1 >= n).mean()), float((cnt - 1 >= 2 * n).mean()), float((cnt - 1 >= n * n / 4).mean())), flush=True)
        if cur > best[0]: best = (cur, [list(b) for b in Bs], name)
    fresh = sample(n, rng, 1500 if n <= 10 else 600)
    s, cnt = score(n, F, [tables(n, b) for b in best[1]], fresh)
    print("n=%2d BEST (from %s) on a fresh sample: mean N = %.3f, mean/n = %.3f, max %d, P[N-1>=n]=%.3f P[N-1>=2n]=%.3f ; bases (exponents) = %s"
          % (n, best[2], s, s / n, int(cnt.max()), float((cnt - 1 >= n).mean()), float((cnt - 1 >= 2 * n).mean()),
             [[int(log[v]) for v in b] for b in best[1]]), flush=True)
