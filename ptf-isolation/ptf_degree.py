"""Threshold degree of every table on the 4-cube (least d such that the table is a strict PTF of degree d, by LP),
and, for the degree-2 moment fibres with two or more tables, the least threshold degree inside the fibre.
Float LP (HiGHS) with margin 1; a table is counted as PTF of degree d only if the LP is feasible."""
import itertools, numpy as np, json
from collections import Counter, defaultdict
from scipy.optimize import linprog
K = 4; pts = list(itertools.product((0, 1), repeat=K)); n = 16
def mat(d):
    mons = [S for e in range(d + 1) for S in itertools.combinations(range(K), e)]
    return np.array([[1.0 if all(x[c] for c in S) else 0.0 for x in pts] for S in mons])
A = {d: mat(d) for d in range(0, K + 1)}
def is_ptf(b, d):
    sg = np.where(b == 1, 1.0, -1.0); M = A[d]
    return linprog(np.zeros(M.shape[0]), A_ub=-(M.T * sg[:, None]), b_ub=-np.ones(n), bounds=(None, None), method='highs').status == 0
deg = np.zeros(1 << n, dtype=np.int8)
for T in range(1 << n):
    b = np.array([(T >> j) & 1 for j in range(n)])
    if T > (T ^ 0xFFFF): deg[T] = deg[T ^ 0xFFFF]; continue      # complement has the same threshold degree
    for d in range(0, K + 1):
        if is_ptf(b, d): deg[T] = d; break
print('threshold degree -> number of tables:', dict(sorted(Counter(int(v) for v in deg).items())), flush=True)
fib = defaultdict(list); A2 = A[2].astype(int)
for T in range(1 << n):
    b = np.array([(T >> j) & 1 for j in range(n)]); fib[tuple(A2 @ b)].append(T)
multi = [v for v in fib.values() if len(v) >= 2]
print(f'degree-2 fibres with >= 2 tables: {len(multi)} (sizes {dict(sorted(Counter(len(v) for v in multi).items()))})')
print('least threshold degree inside such a fibre -> number of fibres:', dict(sorted(Counter(int(min(deg[T] for T in v)) for v in multi).items())))
print('largest threshold degree inside such a fibre -> number of fibres:', dict(sorted(Counter(int(max(deg[T] for T in v)) for v in multi).items())))
json.dump({'deg_hist': {int(k): int(v) for k, v in Counter(int(v) for v in deg).items()}}, open('ptf_degree.json', 'w'))
