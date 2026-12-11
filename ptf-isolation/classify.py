"""Classify tables on small domains: (a) unique point of the LP fibre (strict PTF), (b) singleton Boolean fibre
but not unique in the LP, (c) Boolean fibre with at least two points.  HiGHS through scipy (floats for the LP,
branch and bound for the integer question); the class (b) verdict rests on the solver's infeasibility proof.
usage: classify.py domain time_limit   with domain in cube:k:t | obstruction:l:c:B:t | twosector"""
import sys, itertools, time, json, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
spec = sys.argv[1].split(':'); tl = float(sys.argv[2])
rng = np.random.default_rng(7)
def build(points, k, t):
    rows = {}; ri = []; ci = []
    for j, x in enumerate(points):
        ones = [c for c in range(k) if x[c]]
        for d in range(t + 1):
            for S in itertools.combinations(ones, d):
                ri.append(rows.setdefault(S, len(rows))); ci.append(j)
    return csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(rows), len(points)))
tables = {}
if spec[0] == 'cube':
    k, t = int(spec[1]), int(spec[2]); pts = list(itertools.product((0, 1), repeat=k))
    tables['parity'] = [sum(x) % 2 for x in pts]
elif spec[0] == 'obstruction':
    l, c, B, t = (int(v) for v in spec[1:5]); k = 1 + l + c * B
    e = lambda i: tuple(1 if q == i else 0 for q in range(1, l + 1))
    add = lambda *vs: tuple(sum(x) for x in zip(*vs))
    G = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)]
    frees = list(itertools.product((0, 1), repeat=c * B))
    ok = lambda y: all(sum(y[c * b:c * b + c]) < c for b in range(B))
    pts = [(1,) + z + y for z in itertools.product((0, 1), repeat=l) for y in frees] + [(0,) + z + y for z in G for y in frees] \
        + [(0,) + e(1) + y for y in frees if ok(y)]
    tables['parity of the free bits'] = [sum(x[1 + l:]) % 2 for x in pts]
    tables['parity of all bits'] = [sum(x) % 2 for x in pts]
else:
    import two_sector_domain as D
    Y = D.addresses(); pts = [x for x, s, z in Y]; k = D.K; t = D.T
    tables['parity of the free bits (planted)'] = [D.planted(x, s) for x, s, z in Y]
    tables['extra type all ones'] = [D.planted2(x, s, z) for x, s, z in Y]
    tables['extra type = y_H'] = [D.planted3(x, s, z) for x, s, z in Y]
A = build(pts, k, t); n = len(pts)
for i in range(4): tables[f'random {i}'] = list(rng.integers(0, 2, n))
for i in range(3):
    coef = rng.normal(size=A.shape[0]); tables[f'sign of a random polynomial {i}'] = list((A.T @ coef > 0).astype(int))
base = np.array(tables[list(tables)[0]])
for r in (1, 3):
    tb = base.copy(); tb[rng.choice(n, r, replace=False)] ^= 1; tables[f'{list(tables)[0]} with {r} random flips'] = list(tb)
print(f'{sys.argv[1]}: {n} addresses, {A.shape[0]} rows', flush=True)
out = []
for name, tb in tables.items():
    b0 = np.array(tb); sg = 1 - 2 * b0; M = A.multiply(sg[None, :]).tocsr()
    lp = linprog(-np.ones(n), A_eq=M, b_eq=np.zeros(M.shape[0]), bounds=(0, 1), method='highs', options={'time_limit': tl})
    lpv = -lp.fun if lp.status == 0 else None
    if lpv is not None and lpv < 1e-6:
        cls = '(a) unique in the LP (strict PTF)'; extra = ''
    else:
        t0 = time.time()
        res = milp(np.ones(n), constraints=[LinearConstraint(M, 0, 0), LinearConstraint(csr_matrix(np.ones((1, n))), 1, np.inf)],
                   integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': tl})
        if res.x is not None:
            cls = '(c) fibre has another point'; extra = f', nearest at distance {int(round(res.fun))}{"" if res.status == 0 else " (not proved nearest)"}'
        elif res.status == 2:
            cls = '(b) SINGLETON fibre, NOT unique in the LP'; extra = ''
        else:
            cls = 'undetermined (time limit)'; extra = ''
        extra += f', LP max movement {lpv if lpv is None else round(lpv, 2)}, {time.time()-t0:.0f}s'
    print(f'  {name}: ones {int(b0.sum())}: {cls}{extra}', flush=True)
    out.append({'table': name, 'class': cls})
json.dump(out, open(f'classify-{sys.argv[1].replace(":", "_")}.json', 'w'))
