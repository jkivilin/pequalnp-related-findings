"""For class (b) tables: dimension of the LP fibre P(b0), and for dimension 1 the primitive integer kernel vector v
spanning its line.  If v has an entry of absolute value 2 at a movable address, the lattice points on the line are
b0 + m v, and b0 +- v leaves the cube: P is the segment from b0 to b0 + v/2 ('half-step segment').
Movable set by float LP; the rest exact (sympy nullspace).  usage: segment.py orbits.json 2 | walk-file.json t [max]"""
import sys, json, itertools, numpy as np, sympy
from math import gcd
from functools import reduce
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
src = json.load(open(sys.argv[1])); t = int(sys.argv[2]); mx = int(sys.argv[3]) if len(sys.argv) > 3 else 20
if 'orbits' in src:
    pts = list(itertools.product((0, 1), repeat=4)); names = {''.join(map(str, x)): j for j, x in enumerate(pts)}
    tables = [[1 if j in {names[s] for s in o['representative']} else 0 for j in range(16)] for o in src['orbits']]
else:
    pts = [tuple(x) for x in src['points']]; tables = src['examples_b'][:mx]
n = len(pts); k = len(pts[0])
rows = sorted({S for x in pts for d in range(t + 1) for S in itertools.combinations([c for c in range(k) if x[c]], d)})
Ai = np.array([[1 if all(x[c] for c in S) else 0 for x in pts] for S in rows]); A = Ai.astype(float)
print(f'{sys.argv[1]}: {n} addresses, degree {t}'); half = 0; dims = []
for b0 in tables:
    b0 = np.array(b0); sg = 1 - 2 * b0; M = csr_matrix(A * sg[None, :]); mov = []
    for z in range(n):
        c = np.zeros(n); c[z] = -1
        if -linprog(c, A_eq=M, b_eq=np.zeros(len(rows)), bounds=(0, 1), method='highs').fun > 1e-7: mov.append(z)
    ns = sympy.Matrix(Ai[:, mov]).nullspace(); dims.append(len(ns)); note = ''
    if len(ns) == 1:
        v = ns[0]; L = reduce(lambda a, b: a * b // gcd(a, b), [int(x.q) for x in v]); v = [int(x * L) for x in v]
        g = reduce(gcd, v); v = [x // g for x in v]
        if all(x * s < 0 for x, s in zip(v, sg[mov])): v = [-x for x in v]
        ok_dir = all(x * s > 0 for x, s in zip(v, sg[mov])); m = max(abs(x) for x in v)
        hs = ok_dir and m == 2
        half += hs; note = f'; direction entries {sorted(set(abs(x) for x in v))} (count of 2s: {sum(abs(x) == 2 for x in v)}); half-step segment: {hs}'
    print(f'  ones {int(b0.sum())}: movable {len(mov)}, dim P = {len(ns)}{note}', flush=True)
print(f'  dim P = 1 in {sum(d == 1 for d in dims)} of {len(tables)}; half-step segments {half}; other dimensions {sorted(set(d for d in dims if d != 1))}')
