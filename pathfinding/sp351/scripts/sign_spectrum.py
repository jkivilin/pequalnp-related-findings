"""As sparse_spectrum.py, for the real ensemble used when q = 2: the signed adjacency matrix of a random
3-regular graph with independent fair signs on the edges (this is the matrix A(c) for a uniform labeling c).
Floating point; a sanity look, not a proof. Columns: lambda_1; n^(2/3) (lambda_1 - lambda_2);
sqrt(n) max|v_i|; fraction of |v_i| < eps/sqrt(n) for eps = 0.1 (a real Gaussian gives 0.0797);
participation ratio 1/(n sum v_i^4) (1/3 for a real Gaussian vector)."""
import numpy as np
def random_regular(n, d, rng):
    while True:
        pts = np.repeat(np.arange(n), d); rng.shuffle(pts)
        a, b = pts[0::2], pts[1::2]
        if np.any(a == b): continue
        key = np.minimum(a, b) * n + np.maximum(a, b)
        if len(np.unique(key)) < len(key): continue
        return np.stack([a, b], axis=1)
rng = np.random.default_rng(3512)
for n, reps in ((250, 60), (500, 40), (1000, 30), (2000, 12), (4000, 5)):
    R = []
    for _ in range(reps):
        E = random_regular(n, 3, rng); s = rng.choice([-1.0, 1.0], size=len(E))
        A = np.zeros((n, n)); A[E[:, 0], E[:, 1]] = s; A[E[:, 1], E[:, 0]] = s
        w, V = np.linalg.eigh(A); v = np.abs(V[:, -1])
        R.append((w[-1], (w[-1] - w[-2]) * n ** (2 / 3), v.max() * np.sqrt(n), np.mean(v < 0.1 / np.sqrt(n)),
                  1 / (n * np.sum(v ** 4))))
    R = np.array(R); m = np.median(R, axis=0)
    print(f"n={n:5d} samples {reps:2d}: lambda1 {m[0]:.3f}  n^(2/3)*gap median {m[1]:.2f} min {R[:,1].min():.3f} "
          f"10th pct {np.percentile(R[:,1],10):.2f}  sqrt(n)*max|v| {m[2]:.1f} (max {R[:,2].max():.1f})  "
          f"frac<0.1/sqrt(n) {m[3]:.3f} (max {R[:,3].max():.3f})  PR {m[4]:.3f}", flush=True)
