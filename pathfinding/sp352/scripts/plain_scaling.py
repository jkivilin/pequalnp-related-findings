"""T3 (iii) supplement: how the PLAIN top-eigenvector decoder (q = 2) reacts to L flipped edges as n grows.
Floating point; evidence only. Attacks as in stability.py (random, topv, greedy). Output: one row per
(graph, L, attack, repeat): fraction of labels changed modulo a global flip, 1 - <v,v'>^2, n^(2/3) gap.
usage: python3 -I plain_scaling.py n graphs seed outfile
"""
import sys, time
import numpy as np
import scipy.sparse.linalg as sla

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from edge_stats import random_regular  # noqa: E402
from stability import build, attack, changed  # noqa: E402


def top2(A):
    n = A.shape[0]
    v0 = np.random.default_rng(7).standard_normal(n)
    vals, vecs = sla.eigsh(A, k=3, which='LA', tol=1e-12, ncv=48, maxiter=200000, v0=v0)
    o = np.argsort(vals)[::-1]
    return vals[o], vecs[:, o]


def main():
    n, graphs, seed, outfile = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = np.random.default_rng(seed)
    import stability
    stability.tops = lambda A, k: top2(A)  # greedy attack recomputes the top vector with this solver
    with open(outfile, "a") as f:
        f.write("n\tgraph\tL\tattack\trep\tn23gap\tchg_plain\tone_minus_ov2\tsecs\n")
        f.flush()
        for gi in range(graphs):
            E = random_regular(n, 3, rng)
            s = rng.choice([-1.0, 1.0], size=len(E))
            vals, V = top2(build(n, E, s))
            v = V[:, 0]
            gap = n ** (2 / 3) * (vals[0] - vals[1])
            for L in (1, 4, 16):
                for kind, reps in (("random", 3), ("topv", 1), ("greedy", 1)):
                    for r in range(reps):
                        t0 = time.time()
                        s2 = attack(kind, E, s, v, L, rng, n)
                        _, V2 = top2(build(n, E, s2))
                        v2 = V2[:, 0]
                        row = [n, gi, L, kind, r, gap, changed(v, v2), 1 - float(np.dot(v, v2)) ** 2, time.time() - t0]
                        f.write("\t".join(f"{x:.6g}" if isinstance(x, float) else str(x) for x in row) + "\n")
                        f.flush()


if __name__ == "__main__":
    main()
