#!/usr/bin/env python3
"""Project 195, part B (and one remark for part A): exact checks for the quadratic case.

Z1  All binary polynomials of degree <= 2 on R = 2..6 variables (4,194,304 for R = 6): the inequality
    sum_{x in W} p^|x| <= |W| ((1+p)/2)^(R-2) on a grid of p; near-equalities re-examined exactly; the equality
    cases listed.
Z2  Random quadratics on R = 8, 10, 12.
Z3  Steps of the proof: for random quadratics, the Walsh spectrum is supported on an affine space of
    dimension 2r with magnitudes 2^-r, and the number of negative coefficients is (4^r -+ 2^r)/2; the
    r = 2 inequality 4t + 6t^2 < 3(y - 1) for t < sqrt(8/3) - 1; the r >= 3 numbers.
Z4  Remark for part A: the "tilted mean weight >= h p/(1+p)" route fails for the even-weight code,
    although the inequality itself holds there."""
import itertools, random
from fractions import Fraction as Fr
from math import comb, sqrt
import numpy as np
random.seed(1950); np.random.seed(1950)
PG = [Fr(1, 2 ** k) for k in range(1, 21)] + [Fr(i, 16) for i in range(1, 16)]

print("Z1")
for R in range(2, 7):
    monos = [0] + [1 << i for i in range(R)] + [(1 << i) | (1 << j) for i in range(R) for j in range(i + 1, R)]
    pts = np.arange(1 << R); Mono = np.array([[(1 if (x & m) == m else 0) for x in pts] for m in monos], dtype=np.uint8)
    wt = np.array([bin(x).count("1") for x in pts]); Ind = np.zeros((1 << R, R + 1), dtype=np.int64); Ind[pts, wt] = 1
    nm = len(monos); total = 1 << nm; viol = 0; eqs = []; tested = 0; worst = 0.0
    pf = np.array([[float(p) ** w for p in PG] for w in range(R + 1)]); rf = np.array([((1 + float(p)) / 2) ** (R - 2) for p in PG])
    chunk = 1 << 16
    for start in range(0, total, chunk):
        idx = np.arange(start, min(total, start + chunk), dtype=np.int64)
        co = ((idx[:, None] >> np.arange(nm)) & 1).astype(np.uint8)
        vals = (co @ Mono) & 1; counts = vals.astype(np.int64) @ Ind; W = counts.sum(axis=1); ok = W > 0
        lhs = counts @ pf; rhs = W[:, None] * rf[None, :]
        with np.errstate(divide="ignore", invalid="ignore"): ratio = np.where(ok[:, None], lhs / rhs, 0.0)
        tested += int(ok.sum())
        for i, j in np.argwhere(ratio > 1 - 1e-9):
            c = [int(v) for v in counts[i]]; p = PG[j]
            l = sum(c[w] * p ** w for w in range(R + 1)); r_ = sum(c) * ((1 + p) / 2) ** (R - 2)
            if l > r_: viol += 1
            elif l == r_: eqs.append(int(idx[i]))
        worst = max(worst, float(np.where(ratio > 1 - 1e-9, 0, ratio).max()))
    eqset = sorted(set(eqs)); desc = []
    for e in eqset[:20]:
        co = [(e >> k) & 1 for k in range(nm)]; supp = [x for x in range(1 << R) if (sum(co[k] for k in range(nm) if (x & monos[k]) == monos[k]) & 1)]
        desc.append(supp)
    sub = sum(1 for e in eqset if True)
    # equality sets: check they are coordinate subcubes with exactly two coordinates fixed to zero
    good = 0
    for e in eqset:
        co = [(e >> k) & 1 for k in range(nm)]; supp = [x for x in range(1 << R) if (sum(co[k] for k in range(nm) if (x & monos[k]) == monos[k]) & 1)]
        orall = 0
        for x in supp: orall |= x
        good += (len(supp) == 1 << (R - 2)) and bin(orall).count("1") == R - 2
    print(f"  R = {R}: {tested} polynomials with nonempty W; violations {viol}; polynomials with equality at some p: {len(eqset)}, of which coordinate subcubes with two coordinates fixed to 0: {good} (C(R,2) = {comb(R, 2)}); largest other ratio {worst:.6f}")
    assert viol == 0 and good == len(eqset) == comb(R, 2)

print("Z2")
for R in (8, 10, 12):
    cnt = 0; mx = 0.0
    for trial in range(300):
        lin = random.getrandbits(R); c0 = random.randrange(2); q = [random.getrandbits(R) & ((1 << R) - (1 << (i + 1))) if random.random() < random.choice((0.2, 0.6, 1.0)) else 0 for i in range(R)]
        counts = [0] * (R + 1)
        for x in range(1 << R):
            v = c0 ^ (bin(lin & x).count("1") & 1)
            for i in range(R):
                if (x >> i) & 1: v ^= bin(q[i] & x).count("1") & 1
            if v: counts[bin(x).count("1")] += 1
        W = sum(counts)
        if not W: continue
        for p in PG:
            l = sum(counts[w] * p ** w for w in range(R + 1)); r_ = W * ((1 + p) / 2) ** (R - 2); assert l <= r_; mx = max(mx, float(l / r_))
        cnt += 1
    print(f"  R = {R}: {cnt} random polynomials of degree <= 2, exact rationals on the grid: no violation (largest ratio {mx:.6f})")

print("Z3")
cnt = 0
for trial in range(200):
    R = 6; lin = random.getrandbits(R); c0 = random.randrange(2); q = [random.getrandbits(R) & ((1 << R) - (1 << (i + 1))) for i in range(R)]
    if trial % 3 == 0: q = [qi & random.getrandbits(R) & random.getrandbits(R) for qi in q]
    f = []
    for x in range(1 << R):
        v = c0 ^ (bin(lin & x).count("1") & 1)
        for i in range(R):
            if (x >> i) & 1: v ^= bin(q[i] & x).count("1") & 1
        f.append(1 - 2 * v)
    h = 1; F = f[:]
    while h < len(F):
        for i in range(0, len(F), 2 * h):
            for j in range(i, i + h):
                a, b = F[j], F[j + h]; F[j], F[j + h] = a + b, a - b
        h *= 2
    supp = [a for a in range(1 << R) if F[a]]
    # polar rank
    rows = [sum((((q[i] >> j) & 1) | ((q[j] >> i) & 1)) << j for j in range(R) if j != i) for i in range(R)]
    basis = []
    for v in rows:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    rk = len(basis); r = rk // 2; assert rk % 2 == 0 and len(supp) == 4 ** r and all(abs(F[a]) == (1 << R) >> r for a in supp)
    base = supp[0]; span = []
    for a in supp:
        v = a ^ base
        for b in span: v = min(v, v ^ b)
        if v: span.append(v)
    assert len(span) == 2 * r
    neg = sum(1 for a in supp if F[a] < 0); assert neg in ((4 ** r - 2 ** r) // 2, (4 ** r + 2 ** r) // 2); cnt += 1
print(f"  {cnt} random quadratics on 6 variables: spectrum on an affine space of dimension 2r, magnitudes 2^-r, negative coefficients (4^r -+ 2^r)/2")
tmax = sqrt(8 / 3) - 1; assert all(4 * t + 6 * t * t < 3 * ((1 + t) ** 2 - 1) for t in [i * tmax / 1000 for i in range(1, 1001)])
print(f"  r = 2: 4t + 6t^2 < 3(y - 1) is t < 2/3, and t < sqrt(8/3) - 1 = {tmax:.4f}")
print(f"  r >= 3: y < 16/7 gives t < {sqrt(16 / 7) - 1:.4f} < 13/25, (1 - t)^2 > {(1 - 0.52) ** 2:.4f} > 2/9, and (1 - (7/9)^3)/4 = {(1 - (7 / 9) ** 3) / 4:.4f} > 1/8")

print("Z4")
for R in (4, 10, 40):
    h = R - 1; rows = []
    for p in (Fr(1, 100), Fr(1, 10), Fr(1, 2)):
        M = ((1 + p) ** R + (1 - p) ** R) / 2; dM = R * ((1 + p) ** (R - 1) - (1 - p) ** (R - 1)) / 2
        tilted = p * dM / M; need = h * p / (1 + p); ok = M <= 2 ** h * ((1 + p) / 2) ** h
        rows.append(f"p = {p}: tilted mean {float(tilted):.4f} vs h p/(1+p) = {float(need):.4f}, inequality holds: {ok}")
    print(f"  even-weight code, R = {R} (degree 1, h = {h}): " + "; ".join(rows))
