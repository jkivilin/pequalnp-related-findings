#!/usr/bin/env python3
"""SP281: grid DP for the reward game in y = x + 1/32 >= 0 coordinates; records optimal two-point laws.
mu_k(y) = (k - 2y)/(64-k); reward (3/7)[y13 >= 1/32] + (4/7)[y14 >= 33/32].  Grid step 1/H in y and d."""
import sys
H = int(sys.argv[1]) if len(sys.argv) > 1 else 256
T1 = H // 32; T2 = H + H // 32
hi = 3 * H
def mu(k, t): return (k - 2 * t / H) / (64 - k)
V = [ (3/7 if t >= T1 else 0) + (4/7 if t >= T2 else 0) for t in range(hi + H + 1)]  # stage 14 value at y14 grid... 
# stage 13 -> 14: reward depends on y13 and y14
def step(k, Vn, last=False):
    W = []; pol = []
    for t in range(hi + 1):
        m = min(1.0, max(0.0, mu(k, t)))
        vals = []
        for j in range(H + 1):
            if last:
                v = (3/7 if t >= T1 else 0) + (4/7 if t + j >= T2 else 0)
            else:
                v = Vn[t + j] if t + j < len(Vn) else 1.0
            vals.append(v)
        # lower convex envelope at m*H
        hull = []
        for j, v in enumerate(vals):
            while len(hull) >= 2:
                (j1, v1), (j2, v2) = hull[-2], hull[-1]
                if (v2 - v1) * (j - j2) >= (v - v2) * (j2 - j1): hull.pop()
                else: break
            hull.append((j, v))
        x = m * H; best = None
        for (j1, v1), (j2, v2) in zip(hull, hull[1:]):
            if j1 <= x <= j2:
                best = (v1 + (v2 - v1) * (x - j1) / (j2 - j1), j1, j2); break
        if best is None: best = (hull[-1][1], hull[-1][0], hull[-1][0])
        # monotone fix: mean >= m, so also allowed to use larger mean: take min over x' >= x
        W.append(best[0]); pol.append(best[1:])
    # enforce: value at t is inf over means >= m -> envelope already nondecreasing? take suffix min over larger means not needed if hull increasing
    return W, pol
Vn = None
pols = {}
W, pols[13] = step(13, None, last=True)
for k in range(12, 7, -1):
    W2, pols[k] = step(k, W + [1.0] * (H + 1))
    W = W2
    print(f"k={k} V(0)={W[0]:.5f} min={min(W):.5f}")
# trace optimal policy from y8 = 0
import collections
dist = {0: 1.0}
for k in range(8, 14):
    nd = collections.defaultdict(float)
    for t, p in dist.items():
        if t > hi: nd[t] += p; continue
        j1, j2 = pols[k][t]
        m = min(1.0, max(0.0, mu(k, t))) * H
        if j1 == j2: q = 1.0
        else: q = (j2 - m) / (j2 - j1)
        nd[t + j1] += p * q; nd[t + j2] += p * (1 - q)
    print(f"k={k} -> {k+1}: ", " ".join(f"{t/H:.4f}:{p:.4f}" for t, p in sorted(nd.items()) if p > 1e-9))
    dist = nd
