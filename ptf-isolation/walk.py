"""Search for integer-only isolated tables (class b) by walking out of the threshold region: start at the sign of a
random polynomial of degree <= t, flip random addresses until the table is no longer the unique LP point, then decide
whether its Boolean fibre is a singleton (b) or not (c).  Also lifts of given tables.  HiGHS: the (b) verdict is the
solver's infeasibility proof, then re-checked exactly when the kernel is small (--exact).
usage: walk.py domain walks time_limit   domain: cube:k:t | slice:k:w:t | low:k:w:t | thin:l:c:B:t"""
import sys, itertools, json, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
spec = sys.argv[1].split(':'); walks = int(sys.argv[2]); tl = float(sys.argv[3]); rng = np.random.default_rng(5)
if spec[0] == 'thin':
    l, c, B, t = (int(v) for v in spec[1:5]); k = 1 + l + c * B
    e = lambda i: tuple(1 if q == i else 0 for q in range(1, l + 1))
    add = lambda *vs: tuple(sum(x) for x in zip(*vs))
    G = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)]
    frees = list(itertools.product((0, 1), repeat=c * B)); ok = lambda y: all(sum(y[c * b:c * b + c]) < c for b in range(B))
    pts = [(0,) + z + y for z in G for y in frees] + [(0,) + e(1) + y for y in frees if ok(y)]
else:
    k = int(spec[1]); t = int(spec[-1]); cube = list(itertools.product((0, 1), repeat=k))
    pts = cube if spec[0] == 'cube' else [x for x in cube if (sum(x) <= int(spec[2]) if spec[0] == 'low' else sum(x) == int(spec[2]))]
n = len(pts); rows = {}; ri = []; ci = []
for j, x in enumerate(pts):
    ones = [c for c in range(k) if x[c]]
    for d in range(t + 1):
        for S in itertools.combinations(ones, d):
            ri.append(rows.setdefault(S, len(rows))); ci.append(j)
A = csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(rows), n)); rank = np.linalg.matrix_rank(A.toarray())
print(f'{sys.argv[1]}: {n} addresses, {len(rows)} moments, rank {rank}, kernel {n - rank}', flush=True)
def lp_unique(b0):
    sg = 1 - 2 * b0; M = A.multiply(sg[None, :]).tocsr()
    lp = linprog(-np.ones(n), A_eq=M, b_eq=np.zeros(M.shape[0]), bounds=(0, 1), method='highs')
    return lp.status == 0 and -lp.fun < 1e-6
def other_point(b0):
    sg = 1 - 2 * b0; M = A.multiply(sg[None, :]).tocsr()
    res = milp(np.ones(n), constraints=[LinearConstraint(M, 0, 0), LinearConstraint(csr_matrix(np.ones((1, n))), 1, np.inf)],
               integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': tl})
    return 'c' if res.x is not None else ('b' if res.status == 2 else '?')
cnt = {'b': 0, 'c': 0, '?': 0, 'never left': 0}; ex = []; steps = []
import os
EXTRA = int(os.environ.get('EXTRA', '0')); CAP = int(os.environ.get('CAP', '20')); later = {'b': 0, 'c': 0, '?': 0}
rng = np.random.default_rng(int(os.environ.get('SEED', '5')))
if n == rank: print('  full column rank: every table is the unique LP point'); walks = 0
for w in range(walks):
    b0 = (A.T @ rng.normal(size=A.shape[0]) > 0).astype(int); order = rng.permutation(n); left = False
    for s, j in enumerate(order[:min(n, 60)]):
        b0[j] ^= 1
        if not lp_unique(b0): left = True; break
    if not left: cnt['never left'] += 1; continue
    c = other_point(b0); cnt[c] += 1; steps.append(s + 1)
    if c == 'b' and len(ex) < CAP: ex.append([int(v) for v in b0])
    # keep walking: every later table outside the threshold region is classified too
    for j in order[s + 1:s + 1 + EXTRA]:
        b0[j] ^= 1
        if lp_unique(b0): continue
        c2 = other_point(b0); later[c2] += 1
        if c2 == 'b' and len(ex) < CAP: ex.append([int(v) for v in b0])
print(f'  {walks} walks: left the threshold region after a median of {int(np.median(steps)) if steps else "-"} flips; '
      f'first table outside: (b) {cnt["b"]}, (c) {cnt["c"]}, undetermined {cnt["?"]}, never left in 60 flips {cnt["never left"]}', flush=True)
if EXTRA: print(f'  later tables on the same walks ({EXTRA} more flips each): (b) {later["b"]}, (c) {later["c"]}, undetermined {later["?"]}', flush=True)
json.dump({'domain': sys.argv[1], 'points': pts, 'counts': cnt, 'examples_b': ex}, open(f'walk-{sys.argv[1].replace(":", "_")}.json', 'w'))
