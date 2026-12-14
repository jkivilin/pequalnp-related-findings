#!/usr/bin/env python3
"""SP281: grid DP value functions V_k(y), y = x + 1/32, on grid 1/H (adversary restricted to grid: upper bound).
Exposes V[k] lists. python3 -I dpv.py H  prints samples."""
import sys
import numpy as np
def run(H):
    s = H // 32; T = H + s            # grid index of 33/32
    n = T + 1                         # indices 0..T ; index T means >= 33/32 (value 1)
    V = {}
    def env(vals, m):
        hull = []
        for j, v in enumerate(vals):
            while len(hull) >= 2:
                (j1, v1), (j2, v2) = hull[-2], hull[-1]
                if (v2 - v1) * (j - j2) >= (v - v2) * (j2 - j1): hull.pop()
                else: break
            hull.append((j, v))
        x = m * H
        for (j1, v1), (j2, v2) in zip(hull, hull[1:]):
            if j1 <= x <= j2: return v1 + (v2 - v1) * (x - j1) / (j2 - j1)
        return hull[-1][1]
    # stage 13: value = 3/7[y>=s] + 4/7 * min P(y14 >= T)
    W = []
    for t in range(n):
        if t >= T: W.append(1.0); continue
        m = min(1.0, max(0.0, (13 - 2 * t / H) / 51))
        vals = [(4 / 7 if t + j >= T else 0.0) for j in range(H + 1)]
        W.append((3 / 7 if t >= s else 0.0) + env(vals, m))
    V[13] = W
    for k in range(12, 7, -1):
        Wn = V[k + 1]; W = []
        for t in range(n):
            if t >= T: W.append(1.0); continue
            m = min(1.0, max(0.0, (k - 2 * t / H) / (64 - k)))
            vals = [Wn[min(t + j, T)] for j in range(H + 1)]
            W.append(env(vals, m))
        V[k] = W
    return V
if __name__ == "__main__":
    H = int(sys.argv[1]) if len(sys.argv) > 1 else 256
    V = run(H)
    for k in range(13, 7, -1):
        print(k, " ".join(f"{V[k][int(y * H)]:.4f}" for y in [0, 1/64, 0.03, 1/32, 0.1, 0.3, 0.5, 0.7, 0.8, 0.9, 0.95, 1.0, 1.02, 1.03]))
