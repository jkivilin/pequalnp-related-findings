"""Numerical look at the spectral hypotheses H1-H3 of NOTES.md for the random-phase adjacency matrix of a
random 3-regular graph: A_uv = theta_e for an edge e = {u,v} (theta_e uniform on the unit circle, A Hermitian).
Floating point, a sanity look and not a proof. For comparison: the same graph with complex Gaussian weights.
Per n: medians over samples of lambda_1, n^(2/3) * (lambda_1 - lambda_2), sqrt(n) * ||v||_inf,
the fraction of coordinates with |v_i| < n^(-1/2) / 4, the participation ratio 1 / (n sum |v_i|^4)
(0.5 for a complex Gaussian vector), and a stability probe: change the phases of L random edges and report
1 - |<v, v'>|^2 for the plain top eigenvectors (not the maximiser over deletions of Xiao's Lemma 5.1).
"""
import numpy as np, sys

def random_regular(n, d, rng):
    while True:
        pts = np.repeat(np.arange(n), d); rng.shuffle(pts)
        a, b = pts[0::2], pts[1::2]
        if np.any(a == b): continue
        key = np.minimum(a, b) * n + np.maximum(a, b)
        if len(np.unique(key)) < len(key): continue
        return np.stack([a, b], axis=1)

def matrix(n, edges, w):
    A = np.zeros((n, n), dtype=complex)
    A[edges[:, 0], edges[:, 1]] = w; A[edges[:, 1], edges[:, 0]] = np.conj(w)
    return A

def top(A):
    w, V = np.linalg.eigh(A)
    return w[-1], w[-2], V[:, -1]

rng = np.random.default_rng(351)
for n, reps in ((250, 40), (500, 30), (1000, 20), (2000, 10), (4000, 4)):
    rows = {"phase": [], "gauss": []}
    for _ in range(reps):
        E = random_regular(n, 3, rng); m = len(E)
        for kind in ("phase", "gauss"):
            if kind == "phase":
                w = np.exp(2j * np.pi * rng.random(m))
            else:
                w = (rng.standard_normal(m) + 1j * rng.standard_normal(m)) / np.sqrt(2)
            l1, l2, v = top(matrix(n, E, w))
            av = np.abs(v)
            L = max(1, int(round(n ** 0.15)))
            idx = rng.choice(m, size=L, replace=False); w2 = w.copy()
            w2[idx] = w2[idx] * np.exp(2j * np.pi * rng.random(L)) if kind == "phase" else \
                (rng.standard_normal(L) + 1j * rng.standard_normal(L)) / np.sqrt(2)
            _, _, v2 = top(matrix(n, E, w2))
            rows[kind].append((l1, (l1 - l2) * n ** (2 / 3), av.max() * np.sqrt(n),
                               np.mean(av < 0.25 / np.sqrt(n)), 1 / (n * np.sum(av ** 4)),
                               1 - abs(np.vdot(v, v2)) ** 2, L))
    for kind in ("phase", "gauss"):
        r = np.array(rows[kind]); med = np.median(r, axis=0)
        print(f"n={n:5d} {kind:5s} samples {reps:2d}: lambda1 {med[0]:.3f}  n^(2/3)*gap {med[1]:.2f} "
              f"(min {r[:,1].min():.2f})  sqrt(n)*max|v| {med[2]:.1f} (max {r[:,2].max():.1f})  "
              f"frac small {med[3]:.3f}  PR {med[4]:.3f}  1-overlap^2 after L={int(med[6])} edge changes: "
              f"median {med[5]:.3f}, max {r[:,5].max():.3f}", flush=True)
