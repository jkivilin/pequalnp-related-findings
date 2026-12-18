"""T3 (i)/(ii): top eigenpair statistics of A(c) on random 3-regular graphs, c uniform.
q = 2: A real symmetric signed adjacency matrix, A_uv = (-1)^c_e.
q >= 3: A complex Hermitian, A_uv = zeta^c_e for the edge oriented u -> v (u < v), A_vu = conj.
Sparse Lanczos/Arnoldi (scipy ARPACK) on the top k eigenpairs; floating point, evidence only.
One output row per sample (TSV), written as soon as it is computed.

usage: python3 -I edge_stats.py q n samples seed outfile
"""
import sys, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

EPS0 = (0.003, 0.006, 0.0125, 0.025, 0.05, 0.1)


def random_regular(n, d, rng):
    """Uniform simple d-regular multigraph-free graph: configuration model with rejection."""
    while True:
        pts = np.repeat(np.arange(n), d)
        rng.shuffle(pts)
        a, b = pts[0::2], pts[1::2]
        if np.any(a == b):
            continue
        lo, hi = np.minimum(a, b), np.maximum(a, b)
        key = lo.astype(np.int64) * n + hi
        if len(np.unique(key)) < len(key):
            continue
        return np.stack([lo, hi], axis=1)


def matrix(n, E, q, c):
    if q == 2:
        w = np.where(c == 0, 1.0, -1.0)
        A = sp.coo_matrix((np.concatenate([w, w]), (np.concatenate([E[:, 0], E[:, 1]]),
                                                    np.concatenate([E[:, 1], E[:, 0]]))), shape=(n, n))
    else:
        w = np.exp(2j * np.pi * c / q)
        A = sp.coo_matrix((np.concatenate([w, np.conj(w)]), (np.concatenate([E[:, 0], E[:, 1]]),
                                                             np.concatenate([E[:, 1], E[:, 0]]))), shape=(n, n))
    return A.tocsr()


def top_pairs(A, q, k=4):
    n = A.shape[0]
    rng = np.random.default_rng(12345)
    if q == 2:
        v0 = rng.standard_normal(n)
        vals, vecs = sla.eigsh(A, k=k, which='LA', tol=1e-13, ncv=64, maxiter=200000, v0=v0)
    else:
        v0 = rng.standard_normal(n) + 1j * rng.standard_normal(n)
        vals, vecs = sla.eigs(A, k=k, which='LR', tol=1e-13, ncv=64, maxiter=200000, v0=v0)
        vals = vals.real
    order = np.argsort(vals)[::-1]
    return vals[order], vecs[:, order]


def topmass(av2, k):
    """Sum of the k largest values of |v_i|^2."""
    if k <= 0:
        return 0.0
    return float(np.sum(np.partition(av2, len(av2) - k)[len(av2) - k:]))


def main():
    q, n, samples, seed, outfile = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    rng = np.random.default_rng(seed)
    L3 = int(round(n ** (1 / 3)))
    L4 = int(round(n ** (1 / 4)))
    cols = ["q", "n", "sample", "lambda1", "lambda2", "n23gap", "resid", "sqrtn_max", "PR",
            f"mass4L_L{L3}", f"mass4L_L{L4}", f"gauss_mass4L_L{L3}", f"gauss_mass4L_L{L4}"] + \
           [f"frac_eps{e}" for e in EPS0] + [f"gauss_frac_eps{e}" for e in EPS0] + ["secs"]
    with open(outfile, "a") as f:
        f.write("\t".join(cols) + "\n")
        f.flush()
        for s in range(samples):
            t0 = time.time()
            E = random_regular(n, 3, rng)
            c = rng.integers(0, q, size=len(E))
            A = matrix(n, E, q, c)
            vals, vecs = top_pairs(A, q)
            v = vecs[:, 0]
            v = v / np.linalg.norm(v)
            resid = float(np.linalg.norm(A @ v - vals[0] * v))
            av2 = np.abs(v) ** 2
            # same-size Gaussian comparison vector (real for q = 2, standard complex otherwise)
            if q == 2:
                g = rng.standard_normal(n)
            else:
                g = (rng.standard_normal(n) + 1j * rng.standard_normal(n)) / np.sqrt(2)
            g2 = np.abs(g) ** 2
            g2 = g2 / g2.sum()
            row = [q, n, s, vals[0], vals[1], n ** (2 / 3) * (vals[0] - vals[1]), resid,
                   np.sqrt(n * av2.max()), 1.0 / (n * np.sum(av2 ** 2)),
                   topmass(av2, 4 * L3), topmass(av2, 4 * L4), topmass(g2, 4 * L3), topmass(g2, 4 * L4)]
            row += [float(np.mean(av2 < e * e / n)) for e in EPS0]
            row += [float(np.mean(g2 < e * e / n)) for e in EPS0]
            row += [time.time() - t0]
            f.write("\t".join(f"{x:.6g}" if isinstance(x, float) else str(x) for x in row) + "\n")
            f.flush()


if __name__ == "__main__":
    main()
