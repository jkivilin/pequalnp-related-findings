#!/usr/bin/env python3
"""SP281 (python3 -I gen2.py H [U_EXP]): exact integer step certificate for `reward` (card 5cfe17ebbb6e).
Cells (x-coordinates, H = 32m): cell(x) = min(floor(H*x + m), T), T = H + m; cell i < T is
x in [i/H - 1/32, (i+1)/H - 1/32), cell T is x >= 1.  Values in units 1/U, U = 7 * 2^U_EXP.
Stage k (13 down to 8), cell i < T, reachable j in [i, min(T, i+H)], dm(i,j) = H if j = T else min(H, j+1-i):
   Ap_i*H + B_i*dm(i,j) <= H*G(i,j) + An_i*H                          (line below next table)
   F_i*H(64-k) + An_i*H(64-k) <= Ap_i*H(64-k) + B_i*(H*k - 2*(i+1))   (value at the cell's right end)
 top cell: B_T = 0, F_T + An_T <= Ap_T.
G(i,j) = F_{k+1}(j) for k < 13; G13(i,j) = (3U/7)[i >= m] + (4U/7)[j = T].
Writes cert_H<H>.json with the tables; prints the certified bound min_i F_8(i)/U."""
import sys, json
H = int(sys.argv[1]) if len(sys.argv) > 1 else 64
UE = int(sys.argv[2]) if len(sys.argv) > 2 else 24
assert H % 32 == 0
m = H // 32; T = H + m; U = 7 * 2 ** UE
def dm(i, j): return H if j == T else min(H, j + 1 - i)
def stage(k, G):
    F = []; Ap = []; An = []; B = []
    D = H * (64 - k)
    for i in range(T + 1):
        if i == T:
            v = G(T, T); F.append(v); Ap.append(v); An.append(0); B.append(0); continue
        js = range(i, min(T, i + H) + 1)
        pts = {}
        for j in js:
            d = dm(i, j); g = G(i, j)
            if d not in pts or g < pts[d]: pts[d] = g
        pts = sorted(pts.items())
        # lower convex hull (integers)
        hull = []
        for d, g in pts:
            while len(hull) >= 2:
                (d1, g1), (d2, g2) = hull[-2], hull[-1]
                if (g2 - g1) * (d - d2) >= (g - g2) * (d2 - d1): hull.pop()
                else: break
            hull.append((d, g))
        num = H * k - 2 * (i + 1)        # target t' = num / (64-k) in dm units
        best = None
        cands = [0]
        for (d1, g1), (d2, g2) in zip(hull, hull[1:]):
            if g2 > g1:
                # c = (g2-g1)/(d2-d1) per dm unit; B = floor(c*H)
                cands.append((g2 - g1) * H // (d2 - d1))
        for Bi in set(cands):
            a = min((H * g - Bi * d) // H for d, g in pts)        # floor; then a*H + Bi*d <= H*g
            f = (a * D + Bi * num) // D
            if best is None or f > best[0]: best = (f, a, Bi)
        f, a, Bi = best
        if f < 0: f = 0
        F.append(f); B.append(Bi); Ap.append(max(a, 0)); An.append(max(-a, 0))
    # verify exactly what Lean will check
    for i in range(T + 1):
        if i == T:
            assert B[T] == 0 and F[T] + An[T] <= Ap[T]; continue
        for j in range(i, min(T, i + H) + 1):
            assert Ap[i] * H + B[i] * dm(i, j) <= H * G(i, j) + An[i] * H, (k, i, j)
        assert F[i] * D + An[i] * D <= Ap[i] * D + B[i] * (H * k - 2 * (i + 1))
    return F, Ap, An, B
G13 = lambda i, j: (3 * U // 7 if i >= m else 0) + (4 * U // 7 if j == T else 0)
tabs = {13: stage(13, G13)}
for k in range(12, 7, -1):
    Fn = tabs[k + 1][0]
    tabs[k] = stage(k, lambda i, j, Fn=Fn: Fn[j])
lowF = min(tabs[8][0])
print(f"H={H}: certified bound min F8 = {lowF / U:.6f} (F8 at cell 0: {tabs[8][0][0] / U:.6f})")
json.dump({"H": H, "U": U, "T": T, "m": m, "tabs": {k: v for k, v in tabs.items()}}, open(f"cert_H{H}.json", "w"))
