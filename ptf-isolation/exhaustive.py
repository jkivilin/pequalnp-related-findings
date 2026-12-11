"""All tables on a small domain, classified exactly:
(a) unique point of the LP fibre, (b) singleton Boolean fibre but the LP fibre has another point, (c) Boolean fibre >= 2.
Fibres: by grouping the moment vectors of all 2^n tables.  (a)/(b) for the singletons: a float LP proposes, and an
exact certificate in fractions decides: integer weights with the right strict signs for (a), a rational point of the
LP fibre different from the table for (b).  usage: exhaustive.py cube:k:t | low:k:w:t (points of weight <= w)
 | slice:k:w:t (points of weight exactly w) | obstruction:l:c:B:t"""
import sys, itertools, json, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
spec = sys.argv[1].split(':'); kind = spec[0]
if kind == 'obstruction':
    l, c, B, t = (int(v) for v in spec[1:5]); k = 1 + l + c * B
    e = lambda i: tuple(1 if q == i else 0 for q in range(1, l + 1))
    add = lambda *vs: tuple(sum(x) for x in zip(*vs))
    G = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)]
    frees = list(itertools.product((0, 1), repeat=c * B))
    ok = lambda y: all(sum(y[c * b:c * b + c]) < c for b in range(B))
    pts = [(0,) + z + y for z in G for y in frees] + [(0,) + e(1) + y for y in frees if ok(y)]
else:
    k = int(spec[1]); t = int(spec[-1]); cube = list(itertools.product((0, 1), repeat=k))
    pts = cube if kind == 'cube' else [x for x in cube if (sum(x) <= int(spec[2]) if kind == 'low' else sum(x) == int(spec[2]))]
n = len(pts); assert n <= 22, n
rows = sorted({S for x in pts for d in range(t + 1) for S in itertools.combinations([c for c in range(k) if x[c]], d)}, key=lambda S: (len(S), S))
A = np.array([[1 if all(x[c] for c in S) else 0 for x in pts] for S in rows], dtype=np.int64)
# drop dependent rows (does not change either fibre)
keep = []; 
for i in range(len(rows)):
    if np.linalg.matrix_rank(A[keep + [i]]) > len(keep): keep.append(i)
A = A[keep]; r = len(keep)
N = 1 << n; T = np.arange(N, dtype=np.uint32)
pc = np.array([bin(v).count('1') for v in range(1 << 11)], dtype=np.uint8)
popc = lambda v: pc[v & 2047] + pc[(v >> 11) & 2047]
key1 = np.zeros(N, dtype=np.uint64); key2 = np.zeros(N, dtype=np.uint64)
for i in range(r):
    mask = np.uint32(sum(1 << j for j in range(n) if A[i, j]))
    m = popc(T & mask).astype(np.uint64)
    if i < 12: key1 = key1 * np.uint64(32) + m
    else: key2 = key2 * np.uint64(32) + m
assert r <= 24
order = np.lexsort((key2, key1)); k1 = key1[order]; k2 = key2[order]
same_prev = np.zeros(N, bool); same_prev[1:] = (k1[1:] == k1[:-1]) & (k2[1:] == k2[:-1])
same_next = np.zeros(N, bool); same_next[:-1] = same_prev[1:]
single = order[~same_prev & ~same_next]
nfib = int((~same_prev).sum())
print(f'{sys.argv[1]}: {n} addresses, {len(rows)} moments (rank {r}), {N} tables, {nfib} fibres, {len(single)} singleton fibres', flush=True)
Af = A.astype(float)
def exact_ptf(b0):
    sg = np.where(b0 == 1, 1.0, -1.0)
    # weights c with sg_z * (cA)_z >= 1
    res = linprog(np.zeros(r), A_ub=-(Af.T * sg[:, None]), b_ub=-np.ones(n), bounds=(None, None), method='highs')
    if res.status != 0: return None
    for den in (1, 2, 6, 60, 2520, 10**6):
        cc = [Fr(round(v * den), den) for v in res.x]
        q = [sum(cc[i] * int(A[i, j]) for i in range(r)) for j in range(n)]
        if all((q[j] > 0) if b0[j] else (q[j] < 0) for j in range(n)):
            L = np.lcm.reduce([v.denominator for v in cc]); return [int(v * L) for v in cc]
    return None
def exact_other(b0):
    sg = np.where(b0 == 1, -1.0, 1.0)            # y = b0 + sg*u, u in [0,1]
    res = linprog(-np.ones(n), A_eq=Af * sg[None, :], b_eq=np.zeros(r), bounds=(0, 1), method='highs')
    if res.status != 0 or -res.fun < 1e-7: return None
    u = res.x / 2                                   # strictly inside the cube where it moves
    for den in (1, 2, 4, 6, 12, 60, 2520):
        uu = [Fr(round(v * den), den) for v in u]
        if any(uu) and all(0 <= v <= 1 for v in uu) and all(sum(int(A[i, j]) * int(sg[j]) * uu[j] for j in range(n)) == 0 for i in range(r)):
            return [str(int(b0[j]) + int(sg[j]) * uu[j]) for j in range(n)]
    return None
na = nb = und = 0; ex_b = []; maxw = 0
for Tv in single:
    b0 = np.array([(int(Tv) >> j) & 1 for j in range(n)])
    w = exact_ptf(b0)
    if w is not None:
        na += 1; maxw = max(maxw, max(abs(v) for v in w)); continue
    y = exact_other(b0)
    if y is not None:
        nb += 1
        if len(ex_b) < 5: ex_b.append({'table': [int(v) for v in b0], 'lp_point': y})
    else: und += 1
print(f'  (a) unique in the LP: {na} (largest integer weight found {maxw});  (b) singleton, not unique in the LP: {nb};  '
      f'(c) in a fibre of size >= 2: {N - len(single)};  undetermined: {und}', flush=True)
json.dump({'domain': sys.argv[1], 'points': pts, 'moments': [rows[i] for i in keep], 'a': na, 'b': nb, 'c': N - len(single),
           'undetermined': und, 'examples_b': ex_b}, open(f'exhaustive-{sys.argv[1].replace(":", "_")}.json', 'w'))
