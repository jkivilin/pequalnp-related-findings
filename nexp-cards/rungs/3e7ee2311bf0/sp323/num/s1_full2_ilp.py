#!/usr/bin/env python3
"""python3 -I s1_full2_ilp.py [ilp_seconds]. FULL class at n = 2, case "H spans F2^6": lazy ILP with the basis
e1..e6 forced into H (WLOG: GL_6(F2) is transitive on ordered bases and preserves the class). Constraints are
images avoiding the current H, from the exhaustive rank oracle (copied from s1_small.py). Each round prints
the ILP value (a lower bound for the spanning case when the solve is optimal, or the dual bound on timeout);
when the oracle finds no avoiding image the last optimal ILP value is the exact minimum of the spanning case."""
import sys, itertools, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix


def rank(vs):
    piv = {}
    for v in vs:
        v = int(v)
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)


def avoid_full2(H, limit=300):
    N = 64; inH = np.zeros(N, dtype=bool); inH[list(H)] = True; inH[0] = True
    free = [v for v in range(1, N) if not inH[v]]; d = np.arange(N); found = []
    for a, b, c in itertools.combinations(free, 3):
        if rank([a, b, c]) < 3: continue
        m = ~inH[d] & ~inH[d ^ a] & ~inH[d ^ b] & ~inH[d ^ c]
        C1 = list(np.flatnonzero(m))
        if rank([a, b, c] + C1) < 6: continue
        sel = [a, b, c]
        for x in C1:
            if rank(sel + [x]) > len(sel): sel.append(int(x))
            if len(sel) == 6: break
        pts = [p ^ r for p in (0, a, b, c) for r in (0,) + tuple(sel[3:])]
        found.append(sorted(set(p for p in pts if p)))
        if len(found) >= limit: break
    return found


def solve(cons, fixed, tl):
    nv = 64; rows, cols = [], []
    for i, c in enumerate(cons):
        rows += [i] * len(c); cols += list(c)
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(cons), nv))
    lb = np.zeros(nv); ub = np.ones(nv); lb[fixed] = 1; ub[0] = 0
    res = milp(np.ones(nv), constraints=LinearConstraint(A, lb=1, ub=np.inf), integrality=np.ones(nv),
               bounds=Bounds(lb, ub), options={"disp": False, "time_limit": tl})
    h = None if res.x is None else [int(i) for i in np.flatnonzero(res.x > 0.5)]
    return h, res.status, getattr(res, "mip_dual_bound", None)


if __name__ == "__main__":
    tl = float(sys.argv[1]) if len(sys.argv) > 1 else 300.0
    fixed = [1, 2, 4, 8, 16, 32]; cons = avoid_full2(fixed, 300); t0 = time.time(); r = 0
    while True:
        h, st, dual = solve(cons, fixed, tl); r += 1
        print("round %d: %d constraints, ILP %s %s (dual bound %s), %.0fs" % (
            r, len(cons), "opt" if st == 0 else "status%d" % st, None if h is None else len(h), dual,
            time.time() - t0), flush=True)
        if h is None: break
        new = avoid_full2(h, 300)
        if not new:
            print("certified: H of size %d hits every image; %s" % (len(h), "exact for the spanning case"
                  if st == 0 else "ILP not optimal, so only an upper bound"), h, flush=True)
            break
        cons += new
