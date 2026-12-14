#!/usr/bin/env python3
"""Project 270 rung 1 (self-contained; python3 -I cert.py H).  A step-function certificate for `reward`.
Cells: N = [-1/32, 0), B_j = [j/H, (j+1)/H) for j < H, C = [1, oo).  F_k is constant on cells (value 1 on C).
For x in cell i and d in [0,1] the next state x+d lies in a cell j >= i; a line a_i + b_i*d (b_i >= 0) below the
next stage's cell values at all reachable (i, j) gives F_k(cell i) = a_i + b_i * mu_k(right end of cell i).
Exact rational arithmetic.  Prints the certified lower bound min F_8."""
import sys
from fractions import Fraction as Fr
H = int(sys.argv[1]) if len(sys.argv) > 1 else 8
lows = [Fr(-1, 32)] + [Fr(j, H) for j in range(H)] + [Fr(1)]          # lower ends of cells 0..H+1
ups = [Fr(0)] + [Fr(j + 1, H) for j in range(H)] + [None]               # upper ends (None = infinity)
n = len(lows)
def mu(k, x): return (k - 2 * x - Fr(1, 16)) / (64 - k)
def stage(k, g):
    """g: next-stage cell values (nondecreasing).  Returns (F, lines) for stage k."""
    F = []; lines = []
    for i in range(n):
        if ups[i] is None: F.append(Fr(1)); lines.append((Fr(1), Fr(0))); continue
        # points (dmax_j, g_j): for next cell j the largest possible d is min(1, ups[j] - lows[i])
        pts = []
        for j in range(i, n):
            if lows[j] - ups[i] >= 1: break                # not reachable: needs d >= lows[j] - x > lows[j] - ups[i]
            dmax = Fr(1) if ups[j] is None else min(Fr(1), ups[j] - lows[i])
            pts.append((dmax, g[j]))
        m = max(Fr(0), min(Fr(1), mu(k, ups[i])))
        # best line a + b d with b >= 0 and a + b*dmax_j <= g_j for all j, maximising a + b*m
        best = None
        cands = [(pts[0][1], Fr(0))] + [(min(p[1] for p in pts), Fr(0))]
        for (d1, v1) in pts:
            for (d2, v2) in pts:
                if d2 > d1 and v2 >= v1:
                    b = (v2 - v1) / (d2 - d1); cands.append((v1 - b * d1, b))
        for a, b in cands:
            if b >= 0 and all(a + b * d <= v for d, v in pts):
                val = a + b * m
                if best is None or val > best[0]: best = (val, a, b)
        F.append(best[0]); lines.append((best[1], best[2]))
    return F, lines
def build():
    g14 = [Fr(0)] * (n - 1) + [Fr(1)]
    F, lines = stage(13, g14)
    F13 = [Fr(0)] + [Fr(3, 7) + Fr(4, 7) * F[i] for i in range(1, n - 1)] + [Fr(1)]
    out = {13: (F13, lines)}
    g = F13
    for k in range(12, 7, -1):
        F, lines = stage(k, g); out[k] = (F, lines); g = F
    return out
if __name__ == "__main__":
    out = build()
    for k in range(13, 7, -1):
        F = out[k][0]
        print(f"k = {k}: min F = {float(min(F)):.5f}; cells: " + " ".join(f"{float(v):.3f}" for v in F))
    print(f"H = {H}: certified bound min F_8 = {float(min(out[8][0])):.6f}  (target 0.363)")
