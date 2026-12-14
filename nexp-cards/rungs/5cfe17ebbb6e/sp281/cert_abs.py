#!/usr/bin/env python3
"""SP281 (python3 -I cert_abs.py H): step certificate with ABSOLUTE lines, y = x + 1/32 coordinates.
Cells: [i/H, (i+1)/H) for i < NF = H + H/32 (covering [0, 33/32)), plus [33/32, oo) with value 1.
Stage k (8..13): for cell i pick alpha, b >= 0 with alpha + b*z <= G(z) for z in [lo_i, up_i + 1)
(G = next table, step function); then F_k(i) = alpha + b*(lo_i + mu_k(lo_i)), mu_k(y) = (k-2y)/(64-k).
Stage 13 -> 14: the reward is (3/7)[y13 >= 1/32] + (4/7)[y14 >= 33/32]; G14(z) = (4/7)[z >= 33/32] and the 3/7
is added to F_13 on cells with lo >= 1/32.  Float exploration version."""
import sys
H = int(sys.argv[1]) if len(sys.argv) > 1 else 64
s = H // 32; NF = H + s
def lo(i): return i / H
def best_line(pts, t):
    """pts: list of (zmax_j, g_j) constraints alpha + b*zmax <= g (b >= 0).  maximise alpha + b*t."""
    # LP dual: min over prob on pts with mean(zmax) >= t of mean(g) -- lower convex envelope (nondecr. closure)
    pts = sorted(pts)
    # nondecreasing closure in z: phi(z) = min g over zmax >= z ; the constraint set equivalent
    best = min(g for _, g in pts)
    hull = []
    for z, g in pts:
        while len(hull) >= 2:
            (z1, g1), (z2, g2) = hull[-2], hull[-1]
            if (g2 - g1) * (z - z2) >= (g - g2) * (z2 - z1): hull.pop()
            else: break
        if hull and hull[-1][0] == z:
            if g < hull[-1][1]: hull[-1] = (z, g)
            continue
        hull.append((z, g))
    for (z1, g1), (z2, g2) in zip(hull, hull[1:]):
        if z1 <= t <= z2 and g2 >= g1:
            best = max(best, g1 + (g2 - g1) * (t - z1) / (z2 - z1))
    return best
def stage(k, G):
    F = []
    for i in range(NF):
        pts = []
        for j in range(i, NF + 1):
            if j == NF: pts.append(((i + 1) / H + 1, G[NF])); break   # z up to up_i + 1 in the top cell
            if lo(j) >= (i + 1) / H + 1: break
            zmax = min((j + 1) / H, (i + 1) / H + 1)
            pts.append((zmax, G[j]))
        t = lo(i) + (k - 2 * lo(i)) / (64 - k)
        F.append(best_line(pts, t))
    F.append(1.0)
    return F
G = [0.0] * NF + [4 / 7]
F = stage(13, G)
F = [F[i] + (3 / 7 if i >= s and i < NF else 0) for i in range(NF)] + [1.0]
for k in range(12, 7, -1):
    F = stage(k, F)
print(f"H={H}: min F8 = {min(F):.6f}  F8(0) = {F[0]:.6f}")
