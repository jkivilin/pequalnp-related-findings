#!/usr/bin/env python3
"""Card 6be784f8be1c at small k: does ANY test exist?  (side project 300)

K = GF(2^k), q = 2^k. After scaling, h = d = 1. A test is a set S of pairs (x, v) invariant under x -> x + 1
and v -> v + 1, i.e. a union of cells {x, x+1} x {v, v+1}. Needed: 3 |S| <= q^2 and, for every slope c in
mu * {t : tr t = 0}, more than q/2 points (x, c x) in S.  mu = h/d of the unscaled problem.
For given k and mu this script
  1. solves the LP relaxation (minimum number of cells covering every line with at least q/2 + 1 points);
     if the LP minimum exceeds floor(q^2 / 12) cells, no test exists for this mu;
  2. otherwise looks for an integer solution with the MILP solver (HiGHS via scipy) under a time limit;
  3. re-checks any integer solution directly from the definition and writes it to a file.
Usage: python3 -I cover.py K MU [TIMELIMIT_SECONDS]      (MU as an integer in the polynomial basis)
Needs numpy and scipy.
"""
import sys, time, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
POLY = {4: 0x13, 5: 0x25, 6: 0x43, 7: 0x89, 8: 0x11D, 9: 0x211, 10: 0x409, 11: 0x805, 12: 0x1053}
def field(k):
    q = 1 << k; p = POLY[k]
    exp = [0] * (2 * q); log = [0] * q; x = 1
    for i in range(q - 1):
        exp[i] = x; log[x] = i
        x <<= 1
        if x & q: x ^= p
    assert len(set(exp[:q - 1])) == q - 1
    for i in range(q - 1, 2 * q): exp[i] = exp[i - (q - 1)]
    def mul(a, b): return 0 if a == 0 or b == 0 else exp[log[a] + log[b]]
    def tr(a):
        t = 0; y = a
        for _ in range(k):
            t ^= y; y = mul(y, y)
        assert t in (0, 1)
        return t
    return q, mul, tr
def main():
    k = int(sys.argv[1]); mu = int(sys.argv[2]); tl = float(sys.argv[3]) if len(sys.argv) > 3 else 300.0
    q, mul, tr = field(k)
    half = q // 2
    slopes = sorted({mul(mu, t) for t in range(q) if tr(t) == 0})
    assert len(slopes) == half
    ncell = half * half
    rows, cols, vals = [], [], []
    for li, c in enumerate(slopes):
        cnt = {}
        for x in range(q):
            cell = (x >> 1) * half + (mul(c, x) >> 1)
            cnt[cell] = cnt.get(cell, 0) + 1
        for cell, m in cnt.items():
            rows.append(li); cols.append(cell); vals.append(m)
    A = coo_matrix((vals, (rows, cols)), shape=(half, ncell)).tocsr()
    need = half + 1
    budget = (q * q) // 12
    t0 = time.time()
    res = linprog(np.ones(ncell), A_ub=-A, b_ub=-need * np.ones(half), bounds=(0, 1), method="highs")
    print(f"k={k} mu={mu}: cells {ncell}, lines {half}, each needs {need} points, budget {budget} cells")
    if res.status != 0:
        print("  LP status", res.status, res.message); return
    lpmin = res.fun
    print(f"  LP minimum {lpmin:.3f} cells ({time.time() - t0:.1f} s); "
          f"{'NO TEST for this mu (LP bound above budget)' if lpmin > budget + 1e-6 else 'LP does not exclude'}")
    if lpmin > budget + 1e-6: return
    t0 = time.time()
    cons = [LinearConstraint(A, lb=need * np.ones(half), ub=np.inf),
            LinearConstraint(np.ones((1, ncell)), lb=0, ub=budget)]
    r = milp(np.ones(ncell), constraints=cons, integrality=np.ones(ncell), bounds=Bounds(0, 1),
             options={"time_limit": tl, "mip_rel_gap": 1.0})
    print(f"  MILP status {r.status} ({r.message.strip()[:60]}), {time.time() - t0:.1f} s")
    if r.x is None: return
    y = np.round(r.x).astype(int)
    S = {(x, v) for cx in np.nonzero(y)[0] for x in (2 * (cx // half), 2 * (cx // half) + 1)
         for v in (2 * (cx % half), 2 * (cx % half) + 1)}
    okinv = all(((x ^ 1, v) in S) and ((x, v ^ 1) in S) for (x, v) in S)
    dens = 3 * len(S) <= q * q
    least = min(sum((x, mul(c, x)) in S for x in range(q)) for c in slopes)
    print(f"  direct re-check: invariant {okinv}; |S| = {len(S)}, 3|S| <= q^2: {dens}; "
          f"least line count {least} > q/2 = {half}: {least > half}")
    if okinv and dens and least > half:
        fn = f"witness_k{k}_mu{mu}.txt"
        with open(fn, "w") as fh: fh.write(" ".join(str(int(c)) for c in np.nonzero(y)[0]) + "\n")
        print("  WITNESS written to", fn)
main()
