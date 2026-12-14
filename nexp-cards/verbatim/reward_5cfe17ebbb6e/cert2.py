#!/usr/bin/env python3
"""Project 270 rung 1 (self-contained; python3 -I cert2.py).  Step-function certificate for `reward` on an
arbitrary list of thresholds 0 = t_0 < t_1 < ... < t_n = 1 (cells [-1/32,0), [t_j,t_{j+1}), [1,oo)).
Exact rationals.  build(ths) returns per stage the cell values F and the lines (a, b)."""
import sys
from fractions import Fraction as Fr
def mu(k, x): return (k - 2 * x - Fr(1, 16)) / (64 - k)
def build(ths):
    lows = [Fr(-1, 32)] + list(ths); ups = list(ths) + [None]; n = len(lows)
    def stage(k, g):
        F = []; lines = []
        for i in range(n):
            if ups[i] is None: F.append(Fr(1)); lines.append((Fr(1), Fr(0))); continue
            pts = []
            for j in range(i, n):
                if lows[j] - ups[i] >= 1: break
                dmax = Fr(1) if ups[j] is None else min(Fr(1), ups[j] - lows[i])
                pts.append((dmax, g[j]))
            m = max(Fr(0), min(Fr(1), mu(k, ups[i])))
            best = None; cands = [(min(p[1] for p in pts), Fr(0))]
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
    g14 = [Fr(0)] * (n - 1) + [Fr(1)]
    F, lines = stage(13, g14)
    F13 = [Fr(0)] + [Fr(3, 7) + Fr(4, 7) * F[i] for i in range(1, n - 1)] + [Fr(1)]
    out = {13: (F13, lines)}; g = F13
    for k in range(12, 7, -1):
        F, lines = stage(k, g); out[k] = (F, lines); g = F
    return out, lows, ups
if __name__ == "__main__":
    tests = {
        "uniform 1/32": [Fr(j, 32) for j in range(33)],
        "near 1 fine": [Fr(0), Fr(1, 2), Fr(3, 4), Fr(7, 8), Fr(15, 16), Fr(31, 32), Fr(1)],
        "0, 29/32..1": [Fr(0)] + [Fr(j, 32) for j in range(29, 33)],
        "0, 24/32..1": [Fr(0)] + [Fr(j, 32) for j in range(24, 33)],
        "0,1/2, 24/32..1": [Fr(0), Fr(1, 2)] + [Fr(j, 32) for j in range(24, 33)],
        "0, 28/32..1 by 1/64": [Fr(0)] + [Fr(j, 64) for j in range(56, 65)],
        "0, 15/16, 31/32, 1": [Fr(0), Fr(15, 16), Fr(31, 32), Fr(1)],
        "0, 31/32, 1": [Fr(0), Fr(31, 32), Fr(1)],
        "0, 30/32,31/32, 1, and 1/32 steps to 1/4": [Fr(j, 32) for j in range(0, 9)] + [Fr(30, 32), Fr(31, 32), Fr(1)],
    }
    for name, ths in tests.items():
        out, lows, ups = build(ths)
        print(f"{name:42s} cells {len(lows):3d}  bound {float(min(out[8][0])):.6f}  F8: " + " ".join(f"{float(v):.3f}" for v in out[8][0][:6]))
