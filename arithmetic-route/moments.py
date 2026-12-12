#!/usr/bin/env python3
"""Project 151: exact checks for post 20339618.

Q1  Claim 1, the two local steps over all 16 truth tables: (i) residuals below 1/4096 force
    the rounded values to satisfy the gate equation; (ii) on the X side the squared
    residuals are at most 2e^2 + 2e^4 and 4(e_g^2 + e_1^2 + e_2^2) + 8(e_1^4 + e_2^4).
Q2  Claim 2, the discrepancies of the two main laws: all (a, S) with |a| + |S| <= 4, by
    enumeration of the 2^11 base points of each parity.
Q3  Claim 2, the mixtures: all 11,704 moments of total degree <= 4 in the twelve signs b
    and the ten amplitudes q, exact rationals, at four scales (M, R).
Q4  The amplitude moments, the errors on X for p = 2, 3, 3.5, 4, and the block encoding
    identity C(2R-h, R+q-h) / C(2R, R+q) = C(R+q, h) / C(2R, h).
Q5  (mine) the truncation polynomial tau(t) = sin(m arcsin(t/W)) / sigma used in DONE.md
    section 4: it is a polynomial of odd degree m, tau(0) = 0, tau(1) = 1, bounded on
    [-W, W], and |tau(t) - g| <= 3 |t - g| for g in {0, 1}."""
import itertools, math, random, sys
from fractions import Fraction as Fr
from math import comb
import numpy as np
random.seed(151)

print("Q1")
worst = 0.0
for tt in itertools.product((0, 1), repeat=4):
    b = lambda u, v: tt[0] * (1 - u) * (1 - v) + tt[1] * (1 - u) * v + tt[2] * u * (1 - v) + tt[3] * u * v
    for r1 in (0, 1):
        for r2 in (0, 1):
            for d1 in (-1 / 32, 1 / 32):
                for d2 in (-1 / 32, 1 / 32):
                    worst = max(worst, abs(b(r1 + d1, r2 + d2) - b(r1, r2)))
    for _ in range(300):
        g1, g2 = random.randrange(2), random.randrange(2); g = b(g1, g2)
        e, e1, e2 = (random.uniform(-3, 3) * random.choice((1, 0.1, 0.01)) for _ in range(3))
        q = g + e
        assert (q * q - q) ** 2 <= 2 * e * e + 2 * e ** 4 + 1e-12
        res = (q - b(g1 + e1, g2 + e2)) ** 2
        assert res <= 4 * (e * e + e1 * e1 + e2 * e2) + 8 * (e1 ** 4 + e2 ** 4) + 1e-9
print(f"  rounding: |q - bit| <= 1/32 when (q^2 - q)^2 < 1/4096; the table value moves by at most {worst:.4f}; "
      f"1/32 + 1/64 + {worst:.4f} = {1 / 32 + 1 / 64 + worst:.4f} < 1, so the rounded bits satisfy every gate equation")
print("  X side: both inequalities hold on 4,800 random points over the 16 tables; constant 8, so c = 1/(8 x 4096) = 1/32768")

# ---- the construction ----
TR = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11)]
def base(par):
    pts = [p for p in itertools.product((1, -1), repeat=12) if np.prod(p) == par]
    return np.array(pts, dtype=np.int64)
BX, BY = base(1), base(-1)
def gates(B):
    cols = [B[:, t[0]] * B[:, t[1]] for t in TR] + [B[:, t[0]] * B[:, t[1]] * B[:, t[2]] for t in TR]
    cols.append(cols[4] * cols[5]); cols.append(cols[6] * cols[7])
    return np.stack(cols, axis=1)
GX = gates(BX); GYt = gates(BY)
# main Y: halves replaced by one fair sign eps
BY2 = np.concatenate([BY, BY]); GY = np.concatenate([GYt, GYt]).copy()
eps = np.concatenate([np.ones(len(BY), dtype=np.int64), -np.ones(len(BY), dtype=np.int64)])
GY[:, 8] = eps; GY[:, 9] = eps
def prodcols(A, idx):
    out = np.ones(A.shape[0], dtype=np.int64)
    for i in idx: out = out * A[:, i]
    return out

print("Q2")
disc = []; tested = 0
for i in range(5):
    for a in itertools.combinations(range(12), i):
        pax = prodcols(BX, a); pay = prodcols(BY2, a)
        for j in range(5 - i):
            for S in itertools.combinations(range(10), j):
                ex = Fr(int((pax * prodcols(GX, S)).sum()), len(BX)); ey = Fr(int((pay * prodcols(GY, S)).sum()), len(BY2))
                tested += 1
                if ex != ey: disc.append((a, S, ex - ey))
names = ["p" + "ABCD"[i] for i in range(4)] + ["t" + "ABCD"[i] for i in range(4)] + ["hAB", "hCD"]
cub = [d for d in disc if len(d[1]) == 3]; qua = [d for d in disc if len(d[1]) == 4]
print(f"  {tested} pairs (a, S) tested; nonzero discrepancies: {len(disc)}; with |S| <= 2: {sum(1 for d in disc if len(d[1]) <= 2)}; "
      f"cubic: {len(cub)} (values {sorted(set(d[2] for d in cub))}), of which {sum(1 for d in cub if d[0])} with one base sign; quartic: {len(qua)}")
for a, S, v in disc[:3] + qua: print("     e.g. a =", a, " S =", [names[s] for s in S], " discrepancy", v)
assert len(cub) == 12 and len(qua) == 1 and qua[0][2] == 2 and set(qua[0][1]) == {4, 5, 6, 7} and len(disc) == 13

print("Q3")
Z = np.array(list(itertools.product((1, -1), repeat=10)), dtype=np.int64)
monos = []
for i in range(5):
    for a in itertools.combinations(range(12), i):
        for alpha in itertools.product(range(5), repeat=10):
            pass
        break
    break
def alphas(maxdeg):
    out = []
    def rec(pos, left, cur):
        if pos == 10: out.append(tuple(cur)); return
        for e in range(left + 1): rec(pos + 1, left - e, cur + [e])
    rec(0, maxdeg, []); return out
AL = {k: alphas(k) for k in range(5)}
struct = []      # per monomial: degree in q, main X value, main Y value, component values (X-part, Y-part) without amplitude moments
zcache = {}
def zstats(T):
    if T not in zcache:
        zt = prodcols(Z, T); row = [Fr(int(zt.sum()), len(Z))]
        for (a_c, S_c, dl) in disc:
            zs = prodcols(Z, S_c)
            row.append((Fr(int(zt[zs == 1].sum()), int((zs == 1).sum())), Fr(int(zt[zs == -1].sum()), int((zs == -1).sum()))))
        zcache[T] = row
    return zcache[T]
count = 0
for i in range(5):
    for a in itertools.combinations(range(12), i):
        pax = prodcols(BX, a); pay2 = prodcols(BY2, a); pay = prodcols(BY, a)
        ebx = Fr(int(pax.sum()), len(BX))
        ycond = []
        for (a_c, S_c, dl) in disc:
            sg = 1 if dl > 0 else -1; t = sg * prodcols(BY, a_c)
            ycond.append((Fr(int(pay[t == 1].sum()), len(BY)), Fr(int(pay[t == -1].sum()), len(BY))))
        for alpha in AL[4 - i]:
            T = tuple(j for j in range(10) if alpha[j] % 2); k = sum(alpha)
            mx = Fr(int((pax * prodcols(GX, T)).sum()), len(BX)); my = Fr(int((pay2 * prodcols(GY, T)).sum()), len(BY2))
            zs = zstats(T)
            cx = ebx * zs[0]
            cy = [ycond[c][0] * zs[c + 1][0] + ycond[c][1] * zs[c + 1][1] for c in range(len(disc))]
            struct.append((k, mx, my, cx, cy)); count += 1
print(f"  {count} monomials of total degree <= 4 (signs reduced, amplitudes with exponents)")
assert count == 11704
def scale(M, R):
    M, R = Fr(M), Fr(R)
    pR = (M * M - 1) / (R * R * (R * R - 1)); p1 = (R * R - M * M) / (R * R - 1); assert 0 <= pR and 0 <= p1 and pR + p1 <= 1
    UX = [Fr(1)] + [pR * R ** k + p1 for k in range(1, 5)]; UY = [Fr(1)] + [M ** k / (M * M) for k in range(1, 5)]
    assert UX[2] == UY[2] == 1 and UX[4] == UY[4] == M * M
    w = [abs(dl) * M ** (2 - len(S_c)) for (a_c, S_c, dl) in disc]; tot = 1 + sum(w)
    bad = 0
    for (k, mx, my, cx, cy) in struct:
        ex = (mx + sum(w) * UX[k] * cx) / tot
        ey = (my + sum(wc * UY[k] * c for wc, c in zip(w, cy))) / tot
        bad += ex != ey
    return bad, w, tot, pR, p1
for (M, R) in ((2, 3), (3, 10), (5, 30), (10, 1000)):
    bad, w, tot, pR, p1 = scale(M, R)
    print(f"  M = {M}, R = {R}: mismatching moments among 11,704: {bad}; added mass {sum(w)} on each side")
    assert bad == 0

print("Q4")
for (M, R) in ((10, 10 ** 2), (10, 10 ** 4), (100, 10 ** 4), (100, 10 ** 8), (1000, 10 ** 12)):
    bad, w, tot, pR, p1 = scale(M, R) if (M, R) == (10, 100) else (0,) + scale.__call__(M, R)[1:]
    row = []
    for p in (2, 3, 3.5, 4):
        comp = float(pR) * ((R - 1) ** p + (R + 1) ** p) / 2 + float(p1) * (0 + 2 ** p) / 2 + (1 - float(pR) - float(p1)) * 1
        row.append(float(sum(w) / tot) * comp)
    print(f"  M = {M}, R = {R:.0e}: error of each gate amplitude on X, E|q - gate|^p for p = 2, 3, 3.5, 4: " + ", ".join(f"{x:.3e}" for x in row)
          + f"   (1/M = {1 / M:.0e}, M R^(-1/2) = {M * R ** -0.5:.1e})")
cnt = 0
for R in range(1, 9):
    for q in range(-R, R + 1):
        for h in range(0, 5):
            if h > 2 * R: continue
            lhs = Fr(comb(2 * R - h, R + q - h), comb(2 * R, R + q)) if R + q - h >= 0 else Fr(0)
            assert lhs == Fr(comb(R + q, h), comb(2 * R, h)); cnt += 1
print(f"  block encoding identity: {cnt} cases (R <= 8, all q, h <= 4); the right side is a polynomial of degree h in q")

print("Q5")
from numpy.polynomial import chebyshev as Ch
for m in (3, 5, 9):
    x = np.linspace(-1, 1, 2001); c = np.zeros(m + 1); c[m] = 1
    assert np.allclose(Ch.chebval(x, c) * (-1) ** ((m - 1) // 2), np.sin(m * np.arcsin(x)), atol=1e-9)
worstL = worstB = worstm = 0.0
for W in list(range(4, 60)) + [100, 317, 1000, 12345]:
    th = math.asin(1 / W); m = int(round(math.pi / (2 * th))); m += (m % 2 == 0)
    if abs(m * th - math.pi / 2) > abs((m - 2) * th - math.pi / 2): m -= 2
    sigma = math.sin(m * th); assert sigma >= math.sqrt(3) / 2 - 1e-12
    t = np.linspace(-W, W, 400001); tau = np.sin(m * np.arcsin(t / W)) / sigma
    worstB = max(worstB, float(np.abs(tau).max())); worstm = max(worstm, m / W)
    for g in (0, 1):
        mask = np.abs(t - g) > 1e-9
        worstL = max(worstL, float((np.abs(tau - g)[mask] / np.abs(t - g)[mask]).max()))
print(f"  W from 4 to 12345: odd degree m <= {worstm:.3f} W; sup |tau| <= {worstB:.4f}; sup |tau(t) - g| / |t - g| <= {worstL:.4f} (claimed 3)")
assert worstL <= 3 and worstB <= 1.16
