"""Shape of the top of the spectrum (for hypothesis (C4) of Proposition B'): n^(2/3) (lambda_1 - lambda_k),
k = 2..12, medians over samples, against (k-1)^(2/3) scaling. Floating point; evidence only.
usage: python3 -I top_k.py q n samples seed outfile"""
import sys
import numpy as np
import scipy.sparse.linalg as sla
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from edge_stats import random_regular, matrix  # noqa: E402
q, n, S, seed, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
rng = np.random.default_rng(seed)
rows = []
for _ in range(S):
    E = random_regular(n, 3, rng); c = rng.integers(0, q, size=len(E)); A = matrix(n, E, q, c)
    v0 = rng.standard_normal(n) + (1j * rng.standard_normal(n) if q > 2 else 0)
    if q == 2:
        vals = sla.eigsh(A, k=12, which='LA', tol=1e-12, ncv=80, maxiter=200000, v0=v0, return_eigenvectors=False)
    else:
        vals = sla.eigs(A, k=12, which='LR', tol=1e-12, ncv=80, maxiter=200000, v0=v0, return_eigenvectors=False).real
    vals = np.sort(vals)[::-1]
    rows.append(n ** (2 / 3) * (vals[0] - vals[1:]))
R = np.array(rows)
with open(out, "a") as f:
    f.write(f"q={q} n={n} samples={S}: median n^(2/3)(lam1-lam_k), k=2..12: " + " ".join(f"{x:.3f}" for x in np.median(R, axis=0)) + "\n")
    f.write(f"   ratio to (k-1)^(2/3): " + " ".join(f"{x:.3f}" for x in np.median(R, axis=0) / np.arange(1, 12) ** (2 / 3)) + "\n")
    f.write(f"   10th percentile of min_k n^(2/3)(lam1-lam_k)/(k-1)^(2/3): {np.percentile((R / np.arange(1, 12) ** (2 / 3)).min(axis=1), 10):.3f}\n")
