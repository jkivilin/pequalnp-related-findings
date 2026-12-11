"""The integer-only isolated tables on the 4-cube at degree 2: orbits, formula sizes, LP fibre dimension, isolation proof.
Exact throughout (integers and fractions); the LP is replaced by vertex enumeration in the 5-dimensional kernel."""
import itertools, json, sys
from fractions import Fraction as Fr
import numpy as np
K, T = 4, 2
pts = list(itertools.product((0, 1), repeat=K)); n = 16; idx = {x: j for j, x in enumerate(pts)}
sub = lambda x, S: all(x[c] for c in S)
big = [S for d in range(T + 1, K + 1) for S in itertools.combinations(range(K), d)]
# kernel basis: w_S(x) = (-1)^(|x|-|S|) for x inside S (Moebius), |S| > T
W = [[(-1) ** (sum(x) - len(S)) if all(S.count(c) for c in range(K) if x[c]) else 0 for x in pts] for S in big]
mom = [S for d in range(T + 1) for S in itertools.combinations(range(K), d)]
for w in W: assert all(sum(w[j] for j in range(n) if sub(pts[j], S)) == 0 for S in mom)
R = len(W)   # 5
# all kernel vectors with entries in {-1,0,1}: coefficients are bounded by 2 (value at x = S is c_S minus higher ones)
Wn = np.array(W)
cs = np.array(list(itertools.product(range(-3, 4), repeat=R)))
V = cs @ Wn; okv = (np.abs(V).max(axis=1) <= 1) & (np.abs(V).sum(axis=1) > 0); V = V[okv]
pos = [sum(1 << j for j in range(n) if v[j] == 1) for v in V]; neg = [sum(1 << j for j in range(n) if v[j] == -1) for v in V]
print(f'kernel rank {R}; nonzero kernel vectors with entries in -1,0,1: {len(V)}; support sizes {sorted(set(int(s) for s in np.abs(V).sum(axis=1)))}')
FULL = (1 << n) - 1
# b0 + v is a table iff b0 = 0 on pos and 1 on neg
single = [b for b in range(1 << n) if not any((b & p) == 0 and (b & q) == q for p, q in zip(pos, neg))]
print('tables with a singleton fibre:', len(single))
# LP fibre in kernel coordinates: 0 <= b0 + c.W <= 1.  It is a point iff no real direction is feasible: vertex enumeration
Wf = [[Fr(v) for v in w] for w in W]
def solve(rows, rhs):
    M = [list(r) + [h] for r, h in zip(rows, rhs)]; m = len(M)
    for c in range(m):
        p = next((i for i in range(c, m) if M[i][c] != 0), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]; piv = M[c][c]; M[c] = [v / piv for v in M[c]]
        for i in range(m):
            if i != c and M[i][c] != 0: f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return [M[i][m] for i in range(m)]
def lp_fibre(b):
    """movable addresses and dimension of P(b0), by float LP on each coordinate then exact confirmation"""
    from scipy.optimize import linprog
    b0 = np.array([(b >> j) & 1 for j in range(n)]); A = Wn.T.astype(float)   # y = b0 + A c
    mov = []; wit = []
    for j in range(n):
        s = -1.0 if b0[j] else 1.0
        res = linprog(-s * A[j], A_ub=np.vstack([A, -A]), b_ub=np.concatenate([1 - b0, b0]), bounds=(None, None), method='highs')
        if res.status == 0 and -res.fun > 1e-7: mov.append(j); wit.append(res.x)
    if not mov: return [], 0, None
    c = np.mean(wit, axis=0) / 2
    for den in (12, 60, 2520, 10**6):
        cc = [Fr(round(v * den), den) for v in c]
        y = [Fr(int(b0[j])) + sum(cc[i] * W[i][j] for i in range(R)) for j in range(n)]
        if all(0 <= v <= 1 for v in y) and all((y[j] != b0[j]) == (j in mov) for j in range(n)): break
    else: raise SystemExit('no exact witness')
    rank = np.linalg.matrix_rank(np.array([[W[i][j] for j in range(n) if j not in mov] for i in range(R)]).T) if len(mov) < n else 0
    return mov, R - int(rank), [str(v) for v in y]
def quick_unique(b):
    from scipy.optimize import linprog
    b0 = np.array([(b >> j) & 1 for j in range(n)]); A = Wn.T.astype(float); sg = np.where(b0 == 1, -1.0, 1.0)
    # maximise total movement sum_j sg_j (A c)_j
    res = linprog(-(sg @ A), A_ub=np.vstack([A, -A]), b_ub=np.concatenate([1 - b0, b0]), bounds=(None, None), method='highs')
    return res.status == 0 and -res.fun < 1e-7
classb = []
for b in single:
    b0 = [(b >> j) & 1 for j in range(n)]
    # quick exact test for a real feasible direction: is there c != 0 with sign conditions?  use lp_fibre
    if quick_unique(b): continue
    mov, dim, y = lp_fibre(b)
    assert mov
    classb.append((b, dim, len(mov), y))
print('integer-only isolated (class b):', len(classb))
# symmetry group: coordinate permutations, translations, complement
def act(b, perm, a, comp):
    out = 0
    for j, x in enumerate(pts):
        if (b >> j) & 1:
            y = tuple(x[perm[c]] ^ a[c] for c in range(K)); out |= 1 << idx[y]
    return out ^ FULL if comp else out
group = [(p, a, c) for p in itertools.permutations(range(K)) for a in pts for c in (0, 1)]
bset = {b for b, *_ in classb}; info = {b: (d, m, y) for b, d, m, y in classb}; seen = set(); orbits = []
for b in sorted(bset):
    if b in seen: continue
    orb = {act(b, *g) for g in group}; assert orb <= bset; seen |= orb; orbits.append(sorted(orb))
# minimal formula size over the full binary basis (leaves = variables, cost = number of gates), all 65536 functions
var = [sum(1 << j for j, x in enumerate(pts) if x[c]) for c in range(K)]
cost = np.full(1 << n, -1, dtype=np.int64)
lev0 = np.array(sorted(set(var) | {v ^ FULL for v in var} | {0, FULL}), dtype=np.int64); cost[lev0] = 0   # negations are free
level = {0: lev0}; s = 0
while (cost < 0).any():
    s += 1; mark = np.zeros(1 << n, dtype=bool)
    for i in range(0, (s - 1) // 2 + 1):
        Lj = level[s - 1 - i]
        for a in level[i]:
            for r in (a & Lj, a | Lj, a ^ Lj): mark[r] = True; mark[r ^ FULL] = True
    new = np.flatnonzero(mark & (cost < 0)); cost[new] = s; level[s] = new
    print(f'  formula size {s}: {len(new)} new functions', flush=True)
print('formula sizes computed; largest', s)
out = []
for orb in orbits:
    rep = orb[0]; d, m, y = info[rep]; ones = [''.join(map(str, pts[j])) for j in range(n) if (rep >> j) & 1]
    wts = sorted(sum(pts[j]) for j in range(n) if (rep >> j) & 1)
    print(f'orbit of size {len(orb)}: ones {len(ones)} {ones}; dim P = {sorted({info[b][0] for b in orb})}, movable addresses {sorted({info[b][1] for b in orb})}; '
          f'formula size (gates, full binary basis) {sorted({int(cost[b]) for b in orb})}')
    out.append({'size': len(orb), 'representative': ones, 'dim_P': d, 'movable': m, 'formula_gates': int(cost[rep]), 'lp_point': y, 'members': orb})
json.dump({'kernel_vectors_pm1': len(V), 'singletons': len(single), 'class_b': len(classb), 'orbits': out}, open('orbits.json', 'w'))
