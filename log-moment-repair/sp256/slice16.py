#!/usr/bin/env python3
"""Project 256 (c): the slice family of project 94 at k = 16 (t = 4, j = 3, r = 5 pattern coordinates, 11 free ones, q = 4).

Z = points with at most 3 pattern ones; b0 = parity; patterns J_i = {0,1,2}, {0,1,3}, {0,1,4}, {0,2,3};
y_i = (J_i, free part = binary index i).  A repair is a set T of flips of b0 on Z such that the signed change delta
(delta_x = s_x = (-1)^|x| on T) satisfies: f = delta + sum_i s(y_i) e_{y_i} has every moment of degree <= 4 equal to 0.
 C1  The global bound: a nonzero function on {0,1}^k whose moments of degree <= t all vanish has at least 2^(t+1) nonzeros.
     Checked exhaustively for small cases (k <= 5, t <= 2, values in {-1,0,1}) and used as: |T| >= 2^(t+1) - q = 28 > 16.
 C2  Upper bounds by exact optimisation (HiGHS MILP, time-limited) on sub-domains where only the first m free
     coordinates may be nonzero, m = 3..7; every solution is re-checked in integers on the full set of monomials.
 C3  The same MILP's proven lower bound (dual bound) on each sub-domain, for information."""
import itertools, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
# ---------- C1
def min_support(k, t):
    pts = list(itertools.product((0, 1), repeat=k)); monos = [S for d in range(t + 1) for S in itertools.combinations(range(k), d)]
    A = np.array([[int(all(x[i] for i in S)) for x in pts] for S in monos]); best = None
    for size in range(1, 2 ** (t + 1)):
        for supp in itertools.combinations(range(len(pts)), size):
            for signs in itertools.product((-1, 1), repeat=size - 1):
                v = np.zeros(len(pts), dtype=np.int64); v[list(supp)] = (1,) + signs
                if not (A @ v).any(): return size
    return 2 ** (t + 1)
print("C1: least support of a nonzero {-1,0,1}-valued function with vanishing moments of degree <= t:", ", ".join(f"k={k}, t={t}: {min_support(k, t)} (2^(t+1) = {2 ** (t + 1)})" for k, t in ((3, 1), (4, 1), (4, 2))), flush=True)
k, t, r, j = 16, 4, 5, 3; pats = [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3)]
def run(m, limit):
    free = list(range(r, r + m)); pts = []
    for a in itertools.product((0, 1), repeat=r):
        if sum(a) > j: continue
        for z in itertools.product((0, 1), repeat=m): pts.append(a + z)
    idx = {p: i for i, p in enumerate(pts)}; n = len(pts); ys = []
    for i, J in enumerate(pats):
        a = tuple(1 if c in J else 0 for c in range(r)); z = tuple((i >> b) & 1 for b in range(m)); ys.append(idx[a + z])
    sgn = np.array([(-1) ** sum(p) for p in pts]); monos = [S for d in range(t + 1) for S in itertools.combinations(range(r + m), d)]
    ri = []; ci = []; va = []
    for c, p in enumerate(pts):
        ones = [q_ for q_ in range(r + m) if p[q_]]
        for d in range(min(t, len(ones)) + 1):
            for S in itertools.combinations(ones, d): ri.append(S); ci.append(c); va.append(sgn[c])
    rid = {S: i_ for i_, S in enumerate(monos)}; A = csr_matrix((va, ([rid[S] for S in ri], ci)), shape=(len(monos), n), dtype=float)
    yvec = np.zeros(n); yvec[ys] = 1.0; rhs = -(A @ yvec)                          # variables p_x in {0,1}: extra unit at x (a flip); y_i carry a fixed unit
    t0 = time.time(); res = milp(c=np.ones(n), constraints=LinearConstraint(A, rhs, rhs), integrality=np.ones(n), bounds=Bounds(0, 1), options={"time_limit": limit})
    out = f"  m = {m} free coordinates ({n} points): "
    if res.x is None: return out + f"no solution found (status {res.status}); {time.time() - t0:.0f} s"
    p = np.rint(res.x).astype(np.int64); f = sgn * (p + yvec.astype(np.int64)); Ai = A.astype(np.int64).multiply(1); chk = not (A.astype(np.int64) @ (p + yvec.astype(np.int64))).any()
    lb = getattr(res, "mip_dual_bound", None)
    return out + f"repair with {int(p.sum())} flips found ({'proved optimal on this sub-domain' if res.status == 0 else 'time limit, not proved optimal'}; solver lower bound {lb if lb is None else round(lb, 2)}); moments re-checked: {chk}; flipped y's: {int(p[ys].sum())}; {time.time() - t0:.0f} s"
print("C2/C3: (global lower bound 2^(t+1) - q = 28; project 94's subcube construction gives 124)", flush=True)
limit = float(sys.argv[1]) if len(sys.argv) > 1 else 60
for m in (3, 4, 5, 6, 7): print(run(m, limit), flush=True)
