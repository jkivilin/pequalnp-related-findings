import sys, time, numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from two_sector_domain import *
Y = addresses(); n = len(Y)
rows = {}; ri = []; ci = []
for jx, (x, s, z) in enumerate(Y):
    for S in monos(x):
        r = rows.setdefault(S, len(rows)); ri.append(r); ci.append(jx)
A = csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(rows), n))
SH = tuple(sorted(H + list(SHARED)))
w = np.array([1.0 if (s == 0 and all(x[c] for c in SH)) else 0.0 for x, s, z in Y])
print('built', flush=True)
for name, fn in (('parity', lambda x, s, z: planted(x, s)), ('thinH', planted3)):
    b0 = np.array([fn(x, s, z) for x, s, z in Y], dtype=float)
    # work with flips u in [0,1]: table = b0 + sg*u ; moments unchanged: A (sg u) = 0
    sg = 1 - 2 * b0
    M = A.multiply(sg[None, :]).tocsr()
    for sign in (1, -1):
        t0 = time.time()
        res = linprog(-sign * (w * sg), A_eq=M, b_eq=np.zeros(M.shape[0]), bounds=(0, 1), method=sys.argv[1], options={'time_limit': 300})
        print(name, 'max shift' if sign == 1 else 'min shift', (sign * -res.fun) if res.status == 0 else res.status, f'{time.time()-t0:.0f}s', flush=True)
