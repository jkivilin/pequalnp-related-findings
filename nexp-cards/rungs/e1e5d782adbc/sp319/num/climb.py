#!/usr/bin/env python3
"""Self-contained (python3 -I climb.py). Hill-climb over F2-bases B of K = GF(2^n) to maximise the mean number
of working multipliers on a fixed sample of INDEPENDENT points (x&y not in {0, x, y}; x, y nonzero, distinct).
Moves: b_k <- b_k + b_l, or b_k <- random element (kept only if still a basis). Several restarts, also from
the polynomial basis and (when it exists) the type-I normal basis. Reports the best mean found per n, to
compare with n/4 + 1 (the normal-basis mechanism)."""
import random, sys, time
import numpy as np
POLY = {6:0x43,8:0x11d,10:0x409,12:0x1053}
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
def score(n, F, T, X, Y):
    q, N, exp, log = F; elt, crd = T
    ex, ey, ez = elt[X], elt[Y], elt[X & Y]                     # field elements, all nonzero for independent points
    la = np.arange(N)[None, :]
    cx = crd[exp[la + log[ex][:, None]]]; cy = crd[exp[la + log[ey][:, None]]]; cz = crd[exp[la + log[ez][:, None]]]
    cnt = np.count_nonzero((cx & cy) == cz, axis=1)
    return float(cnt.mean()), int(cnt.max())
def dep(x, y): z = x & y; return x == 0 or y == 0 or x == y or z == 0 or z == x or z == y
rng = random.Random(11)
tl = float(sys.argv[1]) if len(sys.argv) > 1 else 240.0
for n in [6, 8, 10, 12]:
    F = field(n); q, N, exp, log = F
    pts = []
    while len(pts) < (300 if n <= 10 else 150):
        x, y = rng.randrange(q), rng.randrange(q)
        if not dep(x, y): pts.append((x, y))
    X = np.array([p[0] for p in pts]); Y = np.array([p[1] for p in pts])
    starts = [("polynomial", [int(exp[i]) for i in range(n)])]
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        starts.append(("normal type I", [int(exp[(N // p * k) % N]) for k in range(1, n + 1)]))
    for r in range(3):
        while True:
            b = [rng.randrange(1, q) for _ in range(n)]
            if tables(n, b) is not None: starts.append(("random %d" % r, b)); break
    best_all = (0, None)
    for name, b in starts:
        t0 = time.time(); T = tables(n, b); s0, m0 = score(n, F, T, X, Y); cur = s0; steps = acc = 0
        while time.time() - t0 < tl / len(starts):
            b2 = list(b); k = rng.randrange(n)
            if rng.random() < 0.7:
                l = rng.randrange(n)
                if l == k: continue
                b2[k] ^= b2[l]
            else: b2[k] = rng.randrange(1, q)
            T2 = tables(n, b2)
            if T2 is None: continue
            s2, m2 = score(n, F, T2, X, Y); steps += 1
            if s2 >= cur: 
                if s2 > cur: acc += 1
                b, cur = b2, s2
        print("n=%2d start=%-14s start_mean=%6.3f final_mean=%6.3f steps=%d improvements=%d  (n/4+1 = %.2f)" % (n, name, s0, cur, steps, acc, n / 4 + 1), flush=True)
        if cur > best_all[0]: best_all = (cur, list(b))
    # re-score the best basis on a fresh sample
    pts2 = []
    while len(pts2) < 600:
        x, y = rng.randrange(q), rng.randrange(q)
        if not dep(x, y): pts2.append((x, y))
    s, m = score(n, F, tables(n, best_all[1]), np.array([p[0] for p in pts2]), np.array([p[1] for p in pts2]))
    print("n=%2d BEST on a fresh sample of 600: mean=%.3f max=%d ; ratio mean/n = %.3f ; basis=%s" % (n, s, m, s / n, [hex(v) for v in best_all[1]]), flush=True)
