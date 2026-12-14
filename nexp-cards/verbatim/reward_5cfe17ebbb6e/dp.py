#!/usr/bin/env python3
"""Project 270 rung 1 (self-contained; python3 -I dp.py [gridsteps]).  Numerical value of the adversary's optimum
in `reward`: V_k(x) = inf over laws of d in [0,1] with mean >= mu_k(x) of E V_{k+1}(x+d), k = 13..8, where
mu_k(x) = (k - 2x - 1/16)/(64-k) and the last step pays (3/7)[x13>=0] + (4/7)[x14>=1].
Grid on x in [-1/32, 2]; the infimum over laws is the lower convex envelope of d -> V_{k+1}(x+d) at mu."""
import sys
H = int(sys.argv[1]) if len(sys.argv) > 1 else 640        # grid points per unit; 1/32 is a multiple of 1/H
lo = -H // 32; hi = 2 * H; xs = list(range(lo, hi + 1)); X = lambda t: t / H
def mu(k, x): return (k - 2 * x - 1 / 16) / (64 - k)
def env_at(vals, m):
    """lower convex envelope of points (j/H, vals[j]), j = 0..H, evaluated at m in [0,1]; vals nondecreasing."""
    hull = []
    for j, v in enumerate(vals):
        while len(hull) >= 2:
            (j1, v1), (j2, v2) = hull[-2], hull[-1]
            if (v2 - v1) * (j - j2) >= (v - v2) * (j2 - j1): hull.pop()
            else: break
        hull.append((j, v))
    t = m * H
    for (j1, v1), (j2, v2) in zip(hull, hull[1:]):
        if j1 <= t <= j2: return v1 + (v2 - v1) * (t - j1) / (j2 - j1)
    return hull[-1][1]
# stage 13 (exact formula): reward given x13 = x
def h13(x):
    if x >= 1: return 1.0
    if x < 0: return 0.0
    if x == 0: return 3 / 7
    return 3 / 7 + 4 / 7 * max(0.0, (mu(13, x) - 1 + x) / x)
V = {t: h13(X(t)) for t in xs}
ext = lambda V, t: V[t] if t <= hi else 1.0
for k in range(12, 7, -1):
    W = {}
    for t in xs:
        m = min(1.0, max(0.0, mu(k, X(t))))
        W[t] = env_at([ext(V, t + j) for j in range(H + 1)], m)
    V = W
    tmin = min(xs, key=lambda t: V[t])
    print(f"k = {k}: min over x >= -1/32 of V_k = {V[tmin]:.6f} at x = {X(tmin):.5f}; V_k(-1/32) = {V[lo]:.6f}, V_k(0) = {V[0]:.6f}")
print("value of the game (inf over x8):", min(V.values()))
