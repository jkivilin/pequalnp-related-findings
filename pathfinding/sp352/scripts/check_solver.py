"""Cross-check of the sparse top-eigenpair solver against dense eigh (n = 4000) and against a larger
Krylov space (n = 20000). Floating point."""
import sys, numpy as np
sys.path.insert(0, sys.argv[1])
from edge_stats import random_regular, matrix, top_pairs
import scipy.sparse.linalg as sla, scipy.linalg as la
rng = np.random.default_rng(77)
for q in (int(x) for x in sys.argv[2].split(',')):
    for s in range(3):
        n = 4000
        E = random_regular(n, 3, rng); c = rng.integers(0, q, size=len(E)); A = matrix(n, E, q, c)
        vals, vecs = top_pairs(A, q)
        w, V = la.eigh(A.toarray(), driver='evr', subset_by_index=[n - 2, n - 1])
        ov = abs(np.vdot(V[:, -1], vecs[:, 0])) / np.linalg.norm(vecs[:, 0])
        print(f"q={q} n={n} sparse top2 {vals[0]:.12f} {vals[1]:.12f} dense {w[-1]:.12f} {w[-2]:.12f} overlap {ov:.14f}", flush=True)
    for s in range(2):
        n = 20000
        E = random_regular(n, 3, rng); c = rng.integers(0, q, size=len(E)); A = matrix(n, E, q, c)
        vals, vecs = top_pairs(A, q)
        if q == 2:
            v2, _ = sla.eigsh(A, k=12, which='LA', tol=1e-13, ncv=200, maxiter=200000)
        else:
            v2, _ = sla.eigs(A, k=12, which='LR', tol=1e-13, ncv=200, maxiter=200000); v2 = v2.real
        v2 = np.sort(v2)[::-1]
        print(f"q={q} n={n} k=4 top2 {vals[0]:.12f} {vals[1]:.12f}  k=12,ncv=200 top2 {v2[0]:.12f} {v2[1]:.12f}", flush=True)
