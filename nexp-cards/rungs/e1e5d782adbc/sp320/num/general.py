#!/usr/bin/env python3
"""Self-contained (python3 -I general.py [seconds_per_n]). e1e5d782adbc for images in general position.
K = GF(2^n), V = K^3 (3n bits). An image S of the product graph is given by its 3n "letters" p[i][c]
(i < n, c < 3), any F2-basis of V: S = { sum_i c_i : c_i in {0, p[i][0], p[i][1], p[i][2]} }.
N(s) = #{a != 0 : a s in S}. Independent points: X, Y, Z linearly independent over F2.
Hill-climb over letter sets to maximise the mean of N over the independent points of S; starts: random bases,
the aligned normal basis (when n + 1 is prime with 2 primitive), aligned polynomial basis.
Also prints, for uniformly random images, the mean of N - 1 over ALL points (theory: just below 1)."""
import sys, random, time
import numpy as np
POLY = {4: 0x13, 5: 0x25, 6: 0x43}
def field(n):
    q = 1 << n; N = q - 1; P = POLY[n]
    exp = np.zeros(2 * N, dtype=np.int64); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= P
    exp[N:] = exp[:N]; log = np.zeros(q, dtype=np.int64); log[exp[:N]] = np.arange(N)
    return q, N, exp, log
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
def points(n, letters):
    pts = np.zeros(1, dtype=np.int64)
    for i in range(n):
        c = np.array([0] + letters[3 * i: 3 * i + 3], dtype=np.int64)
        pts = (pts[:, None] ^ c[None, :]).ravel()
    return pts
def stats(n, F, letters):
    q, N, exp, log = F; m = q - 1
    pts = points(n, letters); pts = pts[pts != 0]
    inS = np.zeros(1 << (3 * n), dtype=bool); inS[pts] = True
    X = pts & m; Y = (pts >> n) & m; Z = pts >> (2 * n)
    la = np.arange(N)[None, :]
    def mul(E):                                   # a * E for all a != 0 (E may be 0)
        r = exp[la + log[np.where(E == 0, 1, E)][:, None]]
        return np.where((E == 0)[:, None], 0, r)
    img = mul(X) | (mul(Y) << n) | (mul(Z) << (2 * n))
    cnt = inS[img].sum(axis=1)
    dep = (X == 0) | (Y == 0) | (Z == 0) | (X == Y) | (X == Z) | (Y == Z) | ((X ^ Y ^ Z) == 0)
    return cnt, dep
def score(n, F, letters):
    cnt, dep = stats(n, F, letters)
    ind = cnt[~dep]
    return (float(ind.mean()) if len(ind) else 0.0), cnt, dep
def aligned(n, basis):
    L = []
    for b in basis: L += [b, b << n, b | (b << n) | (b << (2 * n))]      # (b,0,0), (0,b,0), (b,b,b)
    return L
rng = random.Random(5); tl = float(sys.argv[1]) if len(sys.argv) > 1 else 300.0
for n in [4, 5, 6]:
    F = field(n); q, N, exp, log = F; dim = 3 * n
    # random images: mean of N - 1 over all points
    ms = []
    for t in range(40 if n < 6 else 12):
        while True:
            L = [rng.randrange(1, 1 << dim) for _ in range(dim)]
            if rank(L) == dim: break
        cnt, dep = stats(n, F, L); ms.append(float((cnt - 1).mean()))
    print("n=%d random images: mean over images of mean(N-1) over all points = %.4f (theory %.4f), max over images %.4f"
          % (n, np.mean(ms), (q - 2) * (4**n - 2) / (8**n - 2), max(ms)), flush=True)
    starts = [("aligned polynomial", aligned(n, [int(exp[i]) for i in range(n)]))]
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        starts.append(("aligned normal", aligned(n, [int(exp[(N // p * k) % N]) for k in range(1, n + 1)])))
    for r in range(3):
        while True:
            L = [rng.randrange(1, 1 << dim) for _ in range(dim)]
            if rank(L) == dim: starts.append(("random %d" % r, L)); break
    best = (0, None, None)
    for name, L in starts:
        t0 = time.time(); cur, cnt, dep = score(n, F, L); s0 = cur; steps = imp = 0
        while time.time() - t0 < tl / len(starts):
            L2 = list(L); k = rng.randrange(dim); r = rng.random()
            if r < 0.6:
                l = rng.randrange(dim)
                if l == k: continue
                L2[k] ^= L2[l]
            elif r < 0.8:                                           # multiply one letter by a field element
                a = int(exp[rng.randrange(N)]); v = L2[k]; m = q - 1
                f = lambda E: int(exp[(log[E] + log[a]) % N]) if E else 0
                L2[k] = f(v & m) | (f((v >> n) & m) << n) | (f(v >> (2 * n)) << (2 * n))
            else: L2[k] = rng.randrange(1, 1 << dim)
            if rank(L2) != dim: continue
            s2, c2, d2 = score(n, F, L2); steps += 1
            if s2 >= cur:
                if s2 > cur: imp += 1
                L, cur, cnt, dep = L2, s2, c2, d2
        ind = cnt[~dep]
        print("n=%d start=%-18s mean_indep: start %.3f -> final %.3f  (steps %d, improvements %d); indep points %d of %d; max N %d; P[N-1>=n]=%.3f P[N-1>=2n]=%.3f"
              % (n, name, s0, cur, steps, imp, len(ind), len(cnt), int(ind.max()), float((ind - 1 >= n).mean()), float((ind - 1 >= 2 * n).mean())), flush=True)
        if cur > best[0]: best = (cur, list(L), name)
    print("n=%d BEST mean over independent points: %.3f (from %s); letters=%s" % (n, best[0], best[2], [hex(v) for v in best[1]]), flush=True)
