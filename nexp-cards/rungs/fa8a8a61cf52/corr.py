#!/usr/bin/env python3
"""Card fa8a8a61cf52 (self-contained; python3 -I corr.py; uses numpy).
The partial answer on the card uses this correlation bound: for u coordinates with nonzero coefficients mod 3 and an
F_2-polynomial p of degree <= t in those coordinates,
      | E_x  omega^(c.x) (-1)^p(x) |  <=  (1 - 3/2^(t+2))^(u/2^(t+1)),      omega = exp(2 pi i/3), x uniform in {0,1}^u.
Replacing x_i by 1 - x_i turns coefficient 2 into 1 (up to a unit factor and a change of p of the same degree), so
c = (1,...,1) is general.  The script computes the exact maximum over ALL p of degree <= t for small (u, t) and
compares it with the bound.  For t = 1 the maximum is (sqrt 3 / 2)^u by a product formula; this is also checked."""
import itertools, math
import numpy as np
def run(u, t, limit=None, seed=0):
    pts = np.array(list(itertools.product((0, 1), repeat=u)), dtype=np.uint8)          # 2^u x u
    monos = [m for d in range(0, t + 1) for m in itertools.combinations(range(u), d)]
    M = np.stack([pts[:, list(m)].all(axis=1) if m else np.ones(len(pts), bool) for m in monos], axis=1).astype(np.uint8)
    w = np.exp(2j * math.pi / 3) ** pts.sum(axis=1)                                     # omega^(sum x)
    k = len(monos); best = 0.0; total = 1 << k
    rng = np.random.default_rng(seed)
    chunk = 1 << 16
    if limit is None or total <= limit:
        idx_iter = (np.arange(s, min(s + chunk, total), dtype=np.int64) for s in range(0, total, chunk)); exact = True
    else:
        idx_iter = (rng.integers(0, total, size=chunk, dtype=np.int64) for _ in range(limit // chunk)); exact = False
    for idx in idx_iter:
        coef = ((idx[:, None] >> np.arange(k, dtype=np.int64)) & 1).astype(np.uint8)   # chunk x k
        vals = (coef.astype(np.int32) @ M.T.astype(np.int32)) & 1                       # chunk x 2^u
        corr = np.abs(((1 - 2 * vals) * w).sum(axis=1)) / len(pts)
        best = max(best, float(corr.max()))
    return best, exact, total
print(" u  t   max correlation       bound      holds   (exact = all polynomials)")
for u, t, limit in ((2, 1, None), (4, 1, None), (6, 1, None), (2, 2, None), (3, 2, None), (4, 2, None), (5, 2, None),
                    (6, 2, None), (3, 3, None), (4, 3, None), (5, 3, None), (7, 2, 1 << 23), (6, 3, 1 << 23)):
    best, exact, total = run(u, t, limit)
    bound = (1 - 3 / 2 ** (t + 2)) ** (u / 2 ** (t + 1))
    extra = f"  (sqrt3/2)^u = {(math.sqrt(3) / 2) ** u:.6f}" if t == 1 else ""
    print(f"{u:2d} {t:2d}   {best:.6f}  {'exact ' if exact else 'sample'}   {bound:.6f}   {best <= bound + 1e-12}{extra}")
