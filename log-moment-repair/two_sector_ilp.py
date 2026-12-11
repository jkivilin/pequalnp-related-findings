"""Job 2, case (A), address level: Boolean tables with the global moments (degree <= 4) of the planted table and a
prescribed shift of the side-0 part of the shared top row H + shared pair.  HiGHS through scipy.
usage: two_sector_ilp.py time_limit parity|thinfull shift [shift ...]"""
import sys, json, time, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
from two_sector_domain import *
tl = float(sys.argv[1]); which = sys.argv[2]; del sys.argv[2]
from scipy.optimize import linprog
Y = addresses(); n = len(Y)
b0 = np.array([(planted(x, s) if which == 'parity' else planted2(x, s, z) if which == 'thinfull' else planted3(x, s, z)) for x, s, z in Y]); sg = 1 - 2 * b0
rows = {}; ri = []; ci = []
for jx, (x, s, z) in enumerate(Y):
    for S in monos(x):
        r = rows.setdefault(S, len(rows)); ri.append(r); ci.append(jx)
A = csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(rows), n))
SH = tuple(sorted(H + list(SHARED)))
side0_sh = np.array([1.0 if (s == 0 and all(x[c] for c in SH)) else 0.0 for x, s, z in Y])
print(f'addresses {n} (side 0: {sum(1 for _,s,_ in Y if s==0)}), rows {len(rows)}, shared row {SH}: side-0 columns {int(side0_sh.sum())}, '
      f'planted side-0 value {int((side0_sh*b0).sum())}', flush=True)
M = A.multiply(sg[None, :]).tocsr()
for shift in [int(v) for v in sys.argv[2:]]:
    cons = [LinearConstraint(M, 0, 0), LinearConstraint(csr_matrix((side0_sh * sg)[None, :]), shift, shift)]
    lp = linprog(np.ones(n), A_eq=csr_matrix(np.vstack([M.toarray(), (side0_sh * sg)[None, :]])), b_eq=np.concatenate([np.zeros(M.shape[0]), [shift]]), bounds=(0, 1), method='highs')
    lpst = f'LP relaxation {"feasible, value %.2f" % lp.fun if lp.status == 0 else "INFEASIBLE"}'
    t0 = time.time()
    res = milp(np.ones(n), constraints=cons, integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': tl})
    if res.x is None:
        print(f'shift {shift:+d}: {lpst}; {"INFEASIBLE (proved by the solver)" if res.status == 2 else "no table found, status %d" % res.status} ({time.time()-t0:.0f}s)', flush=True)
        continue
    f = np.round(res.x).astype(int)
    flips = [list(Y[i][0]) for i in range(n) if f[i]]
    print(f'shift {shift:+d}: {lpst}; Boolean table found, {len(flips)} flips from the planted table ({"minimum" if res.status == 0 else "not proved minimal"}), {time.time()-t0:.0f}s', flush=True)
    json.dump({'shift': shift, 'flips': flips, 'minimal': res.status == 0}, open(f'two_sector_{which}_shift{shift:+d}.json', 'w'))
