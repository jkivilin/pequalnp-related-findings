#!/usr/bin/env python3
"""SP281 (python3 -I cert_pl.py H): piecewise-linear certificate with y-dependent lines (float LP prototype).
y = x + 1/32.  Cells [p_i, p_{i+1}) on [0, 33/32) (uniform width 1/H, H multiple of 32), top cell [33/32, oo) value 1.
Stage k: per cell, line alpha + beta*y + b*z (b >= 0) below G(z) for all y in the cell and z in [y, y+1];
then F_k(y) = alpha + beta*y + b*(y + mu_k(y)) on the cell, mu_k(y) = (k-2y)/(64-k)."""
import sys
import numpy as np
from scipy.optimize import linprog
H = int(sys.argv[1]) if len(sys.argv) > 1 else 32
s = 1 / 32; P = [i / H for i in range(H + H // 32 + 1)]; N = len(P) - 1; TOP = P[-1]
def poly_vertices(y0, y1, z0, z1):
    """vertices of {y0<=y<=y1, y<=z<=y+1, z0<=z<=z1} (z1 may be inf)."""
    cand = []
    ys = [y0, y1]; zs = [z0, z1]
    lines = []  # enumerate intersections of boundary lines
    # boundary: y=y0, y=y1, z=y, z=y+1, z=z0, z=z1
    B = [('y', y0), ('y', y1), ('d', 0.0), ('d', 1.0), ('z', z0)]
    if z1 != float('inf'): B.append(('z', z1))
    def inter(a, b):
        (ta, va), (tb, vb) = a, b
        if ta == tb: return None
        d = {ta: va, tb: vb}
        if 'y' in d and 'z' in d: return (d['y'], d['z'])
        if 'y' in d and 'd' in d: return (d['y'], d['y'] + d['d'])
        if 'z' in d and 'd' in d: return (d['z'] - d['d'], d['z'])
    eps = 1e-12
    for a in range(len(B)):
        for b in range(a + 1, len(B)):
            v = inter(B[a], B[b])
            if v is None: continue
            y, z = v
            if y0 - eps <= y <= y1 + eps and y - eps <= z <= y + 1 + eps and z0 - eps <= z <= z1 + eps:
                cand.append((y, z))
    return cand
TOPV = 1.0
def stage(k, G):
    """G: list of (g0, g1) per cell (value g0 + g1*(z - p_j)); top value 1.  Returns list of (c0, c1) for F_k."""
    out = []
    for i in range(N):
        y0, y1 = P[i], P[i + 1]
        A = []; rhs = []
        for j in range(N + 1):
            z0 = P[j] if j < N else TOP; z1 = P[j + 1] if j < N else float('inf')
            if z0 >= y1 + 1 or z1 <= y0: continue   # half-open cells: region empty
            g0, g1 = G[j] if j < N else (1.0, 0.0)
            for (y, z) in poly_vertices(y0, y1, z0, z1):
                # alpha + beta*y + b*z <= g0 + g1*(z - z0)
                A.append([1.0, y, z]); rhs.append(g0 + g1 * (z - z0) if j < N else TOPV)
        # objective: maximise F(y0) + F(y1), F(y) = alpha + beta*y + b*(y + mu(y))
        t0 = y0 + (k - 2 * y0) / (64 - k); t1 = y1 + (k - 2 * y1) / (64 - k)
        c = -np.array([2.0, y0 + y1, t0 + t1])
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(rhs), bounds=[(None, None), (None, None), (0, None)], method='highs')
        al, be, b = res.x
        # F(y) on the cell as value at y0 and slope
        F0 = al + be * y0 + b * t0; F1 = al + be * y1 + b * t1
        out.append((F0, (F1 - F0) / (y1 - y0)))
    return out
G = [(0.0, 0.0)] * N; TOPV = 4 / 7
F = stage(13, G)
F = [(c0 + (3 / 7 if P[i] >= s - 1e-12 else 0), c1) for i, (c0, c1) in enumerate(F)]
TOPV = 1.0
for k in range(12, 7, -1):
    F = stage(k, F)
mins = min(min(c0, c0 + c1 * (P[i + 1] - P[i])) for i, (c0, c1) in enumerate(F))
print(f"H={H}: min F8 over cells = {mins:.6f}; F8(0) = {F[0][0]:.6f}")
