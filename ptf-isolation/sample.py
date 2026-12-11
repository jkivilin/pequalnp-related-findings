"""Sampled classification near the threshold boundary: sign of a random polynomial of degree <= t, then j random flips.
(a) LP unique; (b) singleton fibre, LP not unique; (c) fibre >= 2.  HiGHS (floats; the (b) verdict is the solver's
infeasibility proof for 'another 0/1 point exists').  usage: sample.py domain samples time_limit [maxflips]"""
import sys, itertools, time, json, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
spec = sys.argv[1].split(':'); ns = int(sys.argv[2]); tl = float(sys.argv[3]); mf = int(sys.argv[4]) if len(sys.argv) > 4 else 6
rng = np.random.default_rng(11)
if spec[0] == 'cube':
    k, t = int(spec[1]), int(spec[2]); pts = list(itertools.product((0, 1), repeat=k))
elif spec[0] == 'obstruction':
    l, c, B, t = (int(v) for v in spec[1:5]); k = 1 + l + c * B
    e = lambda i: tuple(1 if q == i else 0 for q in range(1, l + 1))
    add = lambda *vs: tuple(sum(x) for x in zip(*vs))
    G = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)]
    frees = list(itertools.product((0, 1), repeat=c * B))
    ok = lambda y: all(sum(y[c * b:c * b + c]) < c for b in range(B))
    pts = ([(1,) + z + y for z in itertools.product((0, 1), repeat=l) for y in frees] if spec[-1] != 'thin' else []) \
        + [(0,) + z + y for z in G for y in frees] + [(0,) + e(1) + y for y in frees if ok(y)]
n = len(pts); rows = {}; ri = []; ci = []
for j, x in enumerate(pts):
    ones = [c for c in range(k) if x[c]]
    for d in range(t + 1):
        for S in itertools.combinations(ones, d):
            ri.append(rows.setdefault(S, len(rows))); ci.append(j)
A = csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(rows), n))
print(f'{sys.argv[1]}: {n} addresses, {A.shape[0]} moments', flush=True)
def classify(b0):
    sg = 1 - 2 * b0; M = A.multiply(sg[None, :]).tocsr()
    lp = linprog(-np.ones(n), A_eq=M, b_eq=np.zeros(M.shape[0]), bounds=(0, 1), method='highs')
    if lp.status == 0 and -lp.fun < 1e-6: return 'a'
    res = milp(np.ones(n), constraints=[LinearConstraint(M, 0, 0), LinearConstraint(csr_matrix(np.ones((1, n))), 1, np.inf)],
               integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': tl})
    return 'c' if res.x is not None else ('b' if res.status == 2 else '?')
out = {}; ex = []
for j in range(0, mf + 1):
    cnt = {'a': 0, 'b': 0, 'c': 0, '?': 0}
    for s in range(ns):
        b0 = (A.T @ rng.normal(size=A.shape[0]) > 0).astype(int)
        if j: b0[rng.choice(n, j, replace=False)] ^= 1
        c = classify(b0); cnt[c] += 1
        if c == 'b' and len(ex) < 3: ex.append([int(v) for v in b0])
    out[j] = cnt
    print(f'  {j} flips: (a) {cnt["a"]}  (b) {cnt["b"]}  (c) {cnt["c"]}  undetermined {cnt["?"]}', flush=True)
json.dump({'domain': sys.argv[1], 'counts': out, 'examples_b': ex}, open(f'sample-{sys.argv[1].replace(":", "_")}.json', 'w'))
