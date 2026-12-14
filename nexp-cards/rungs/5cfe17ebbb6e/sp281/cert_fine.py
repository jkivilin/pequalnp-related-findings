#!/usr/bin/env python3
"""SP281 (self-contained; python3 -I cert_fine.py H).  Step-function certificate for `reward` (card 5cfe17ebbb6e)
with uniform cells of width 1/H on [-1/32, 1) (H a multiple of 32), plus the cell [1, oo).
Cell i (i < NC-1) is [lo_i, lo_i + 1/H), lo_i = -1/32 + i/H.  F_k constant on cells; a line a_i + b_i d (b_i >= 0)
below the next table at every reachable cell j with d up to dmax(i,j) = min(1, up_j - lo_i); then
F_k(i) = a_i + b_i * mu_k(up_i) (mu decreasing in x).  Float version for exploration."""
import sys
H = int(sys.argv[1]) if len(sys.argv) > 1 else 64
assert H % 32 == 0
off = H // 32                          # number of negative cells
NC = off + H + 1                       # cells 0..off+H-1 finite, last = [1,oo)
lo = lambda i: (i - off) / H
up = lambda i: (i - off + 1) / H if i < NC - 1 else None
def mu(k, x): return (k - 2 * x - 1 / 16) / (64 - k)
def stage(k, g):
    F = []
    for i in range(NC):
        if i == NC - 1: F.append(1.0); continue
        pts = []
        for j in range(i, NC):
            if j < NC - 1 and lo(j) - up(i) >= 1: break
            dmax = 1.0 if j == NC - 1 else min(1.0, up(j) - lo(i))
            pts.append((dmax, g[j]))
        m = max(0.0, min(1.0, mu(k, up(i))))
        # lower convex envelope of a staircase-type constraint set: best line a + b d below pts (only b >= 0)
        # maximise a + b m: LP in 2 vars; evaluate the lower hull of pts at m (pts sorted by d, take min value per d)
        pts.sort()
        hull = []
        for d, v in pts:
            # we need line below all points; the lower convex hull of points; with b >= 0 restriction
            while len(hull) >= 2:
                (d1, v1), (d2, v2) = hull[-2], hull[-1]
                if (v2 - v1) * (d - d2) >= (v - v2) * (d2 - d1): hull.pop()
                else: break
            if hull and hull[-1][0] == d:
                if v < hull[-1][1]: hull[-1] = (d, v)
                continue
            hull.append((d, v))
        # b >= 0: the envelope restricted to nondecreasing part; with mins first
        vmin = min(v for _, v in pts)
        best = vmin
        for (d1, v1), (d2, v2) in zip(hull, hull[1:]):
            if d1 <= m <= d2 and v2 >= v1:
                best = max(best, v1 + (v2 - v1) * (m - d1) / (d2 - d1))
        if m >= hull[-1][0]: best = max(best, hull[-1][1])
        F.append(best)
    return F
g14 = [0.0] * (NC - 1) + [1.0]
F = stage(13, g14)
F13 = [ (0.0 if i < off else 3/7) + 4/7 * F[i] if i < NC - 1 else 1.0 for i in range(NC)]
g = F13
for k in range(12, 7, -1):
    g = stage(k, g)
print(f"H={H}: min F8 = {min(g):.6f}, F8(first cell) = {g[0]:.6f}")
