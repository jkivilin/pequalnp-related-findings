#!/usr/bin/env python3
"""Project 256 (b), variant with the objective "fewest changed entries": case B of project 94, L = 7, t = 4, row = type labels {1,2} of side 0 and {1,2} of side 1 (index 16).
Which shifts 16*k of the side-0 row count can a 0/1 table reach while keeping every moment of degree <= 4 of the
planted parity table?  Self-contained: the domain is the one of project 94's caseb_domain.py (copied below).
Method: mixed-integer feasibility (HiGHS through scipy.optimize.milp), binary variables = table entries,
equalities A y = A b0 and w.y = w.b0 + shift; a time limit per shift; every returned table is re-checked in exact
integer arithmetic.  'infeasible' is HiGHS's verdict (not independently certified); 'time limit' means undecided.
usage: caseb_reach.py TIME_LIMIT_SECONDS shift1 shift2 ..."""
import itertools, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix, vstack
L = 7; T = 4; K = 2 * L + 3; H = [2 * L + 1, 2 * L + 2]; h = (L + 1) // 2
TYPE = {0: list(range(1, L + 1)), 1: list(range(L + 1, 2 * L + 1))}
BLOCKS = {0: [TYPE[1][:h] + [H[0]], TYPE[1][h:] + [H[1]]], 1: [TYPE[0][:h] + [H[0]], TYPE[0][h:] + [H[1]]]}
def e(i): return tuple(1 if q == i else 0 for q in range(1, L + 1))
def add(*vs): return tuple(sum(x) for x in zip(*vs))
G = [tuple([0] * L), e(L), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, L + 1)]
E1 = e(1)
def addresses():
    out = []
    for side in (0, 1):
        free = [c for b in BLOCKS[side] for c in b]
        for z in G + [E1]:
            for bits in itertools.product((0, 1), repeat=len(free)):
                y = dict(zip(free, bits))
                if z == E1 and any(all(y[c] for c in b) for b in BLOCKS[side]): continue
                x = [0] * K; x[0] = side
                for lab in range(1, L + 1): x[TYPE[side][lab - 1]] = z[lab - 1]
                for c, v in y.items(): x[c] = v
                out.append((tuple(x), side, z))
    return out
def monos(x):
    ones = [c for c in range(K) if x[c]]
    for dd in range(T + 1):
        for S in itertools.combinations(ones, dd): yield S
limit = float(sys.argv[1]); shifts = [int(v) for v in sys.argv[2:]]
Y = addresses(); N = len(Y); rows = {}; ri = []; ci = []
for j, (x, s, z) in enumerate(Y):
    for S in monos(x):
        ri.append(rows.setdefault(S, len(rows))); ci.append(j)
A = csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(rows), N))
Rw = tuple(sorted([TYPE[0][0], TYPE[0][1], TYPE[1][0], TYPE[1][1]]))
w = np.array([1.0 if (s == 0 and all(x[c] for c in Rw)) else 0.0 for x, s, z in Y])
b0 = np.array([sum(x[c] for bl in BLOCKS[s] for c in bl) % 2 for x, s, z in Y], dtype=float)
rhs = A @ b0; base = int(w @ b0)
print(f"L = 7: {N} addresses, {len(rows)} moment rows; row {Rw}: planted count {base} of {int(w.sum())}", flush=True)
Ai = A.astype(np.int64); rhs_i = (Ai @ b0.astype(np.int64))
for sh in shifts:
    if not 0 <= base + sh <= int(w.sum()): print(f"shift {sh:+d}: outside the range 0..{int(w.sum())}", flush=True); continue
    t0 = time.time()
    cons = LinearConstraint(vstack([A, csr_matrix(w)]), np.concatenate([rhs, [base + sh]]), np.concatenate([rhs, [base + sh]]))
    # objective: number of entries that differ from the planted table (cost 1 - 2 b0 per unit of y, plus a constant)
    res = milp(c=1.0 - 2.0 * b0, constraints=cons, integrality=np.ones(N), bounds=Bounds(0, 1), options={"time_limit": limit, "presolve": True})
    verdict = {0: "FEASIBLE", 1: "time/iteration limit (undecided)", 2: "infeasible (HiGHS)", 3: "unbounded", 4: "other"}.get(res.status, str(res.status))
    extra = ""
    if res.x is not None and res.status in (0, 1):
        y = np.rint(res.x).astype(np.int64); okc = bool((Ai @ y == rhs_i).all()) and int(w.astype(np.int64) @ y) == base + sh and set(np.unique(y)) <= {0, 1}
        extra = f"; table re-checked in integers: {okc}; it differs from the planted table in {int((y != b0.astype(np.int64)).sum())} entries"
        if okc: verdict = "FEASIBLE"
    print(f"shift {sh:+d} (count {base + sh}): {verdict}{extra}; {time.time() - t0:.0f} s", flush=True)
