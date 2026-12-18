"""T3 (iii): direct stability experiment for q = 2 on random 3-regular graphs. Floating point; evidence only.

Decoders (both are functions of the signed matrix alone, compared modulo a global sign flip):
  plain  : sign pattern of the top eigenvector of A;
  maxmin : sign pattern of an APPROXIMATE maximiser of Phi(w) = min_{|J| <= M} w_{-J}^T A w_{-J}, M = 2L,
           over unit w. The inner minimum is computed GREEDILY (exact marginal gains, so the value is an
           upper bound for the true inner minimum); the outer maximum by projected supergradient ascent on
           the sphere (2000 steps, step 0.3/sqrt(t+1)), started from each of the top 6 eigenvectors of A,
           keeping the best value found. opt_noise = labels changed between 2000 and 3000 steps on the same A.
           Neither step is exact: this is an approximation of the decoder of Theorem 3, not the decoder.
Attacks (L edges of c flipped):
  random : L uniformly random edges;
  topv   : for the vertices in decreasing |v_i| (v = top eigenvector of A(c)), the incident edge whose flip
           lowers v^T A v most, until L edges are chosen;
  greedy : L rounds of "flip the edge with the largest first-order drop 4 A_uv v_u v_v of lambda_1",
           recomputing the top eigenvector after every flip.
Reported per (graph, L, attack): fraction of vertices whose label changed, modulo a global flip, for each
decoder; |<v, v'>|^2 for the plain eigenvectors; n^(2/3) gap of A(c); and the approximate Phi values.

usage: python3 -I stability.py n graphs seed outfile
"""
import sys, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from edge_stats import random_regular  # noqa: E402


def build(n, E, s):
    r = np.concatenate([E[:, 0], E[:, 1]]); c = np.concatenate([E[:, 1], E[:, 0]])
    return sp.csr_matrix((np.concatenate([s, s]), (r, c)), shape=(n, n))


def tops(A, k):
    v0 = np.ones(A.shape[0]) + 0.01 * np.arange(A.shape[0]) / A.shape[0]
    vals, vecs = sla.eigsh(A, k=k, which='LA', tol=1e-12, ncv=max(40, 3 * k), maxiter=100000, v0=v0)
    o = np.argsort(vals)[::-1]
    return vals[o], vecs[:, o]


def inner_min(A, w, M):
    """Greedy minimisation of w_{-J}^T A w_{-J} over |J| <= M (exact marginal gains). Returns (value, J)."""
    y = A @ w
    val = float(w @ y)
    delta = -2.0 * w * y
    ip, ix, dt = A.indptr, A.indices, A.data
    J = []
    for _ in range(M):
        j = int(np.argmin(delta))
        if delta[j] >= 0:
            break
        val += float(delta[j])
        J.append(j)
        delta[j] = np.inf
        for k in range(ip[j], ip[j + 1]):
            i = ix[k]
            if delta[i] != np.inf:
                delta[i] += 2.0 * w[i] * dt[k] * w[j]
    return val, J


def maxmin(A, M, starts, iters=2000, eta0=0.3):
    best_val, best_w = -np.inf, None
    n = A.shape[0]
    for w0 in starts.T:
        w = w0 / np.linalg.norm(w0)
        for t in range(iters):
            val, J = inner_min(A, w, M)
            if val > best_val:
                best_val, best_w = val, w.copy()
            p = w.copy(); p[J] = 0.0
            g = A @ p; g[J] = 0.0
            g = 2.0 * (g - val * w)
            w = w + (eta0 / np.sqrt(t + 1.0)) * g
            w /= np.linalg.norm(w)
    return best_val, best_w


def changed(w1, w2):
    d = int(np.sum(np.sign(w1) != np.sign(w2)))
    return min(d, len(w1) - d) / len(w1)


def attack(kind, E, s, v, L, rng, n):
    s2 = s.copy()
    if kind == "random":
        idx = rng.choice(len(E), size=L, replace=False)
        s2[idx] *= -1
        return s2
    if kind == "topv":
        inc = [[] for _ in range(n)]
        for e, (a, b) in enumerate(E):
            inc[a].append(e); inc[b].append(e)
        chosen = []
        for u in np.argsort(-np.abs(v)):
            cand = [e for e in inc[u] if e not in chosen]
            if not cand:
                continue
            e = max(cand, key=lambda e: s[e] * v[E[e, 0]] * v[E[e, 1]])
            chosen.append(e)
            if len(chosen) == L:
                break
        s2[chosen] *= -1
        return s2
    if kind == "greedy":
        for _ in range(L):
            _, V = tops(build(n, E, s2), 1)
            x = V[:, 0]
            score = s2 * x[E[:, 0]] * x[E[:, 1]]
            s2[int(np.argmax(score))] *= -1
        return s2
    raise ValueError(kind)


def main():
    n, graphs, seed, outfile = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = np.random.default_rng(seed)
    Ls = sorted(set([int(round(n ** 0.25)), int(round(n ** (1 / 3))), int(round(n ** 0.5))]))
    with open(outfile, "a") as f:
        f.write("n\tgraph\tL\tattack\tn23gap\tov2_plain\tchg_plain\tchg_maxmin\tphi_c\tphi_ca\tlam1_c\tlam1_ca\topt_noise\tsecs\n")
        f.flush()
        for gi in range(graphs):
            E = random_regular(n, 3, rng)
            s = rng.choice([-1.0, 1.0], size=len(E))
            A = build(n, E, s)
            vals, V = tops(A, 6)
            v = V[:, 0]
            gap = n ** (2 / 3) * (vals[0] - vals[1])
            for L in Ls:
                M = 2 * L
                phi_c, w_c = maxmin(A, M, V)
                # optimiser imprecision: same input, 1.5 times the iterations
                _, w_c2 = maxmin(A, M, V, iters=3000)
                noise = changed(w_c, w_c2)
                for kind in ("random", "topv", "greedy"):
                    t0 = time.time()
                    s2 = attack(kind, E, s, v, L, rng, n)
                    A2 = build(n, E, s2)
                    vals2, V2 = tops(A2, 6)
                    phi_ca, w_ca = maxmin(A2, M, V2)
                    row = [n, gi, L, kind, gap, float(np.dot(v, V2[:, 0]) ** 2), changed(v, V2[:, 0]),
                           changed(w_c, w_ca), phi_c, phi_ca, vals[0], vals2[0], noise, time.time() - t0]
                    f.write("\t".join(f"{x:.6g}" if isinstance(x, float) else str(x) for x in row) + "\n")
                    f.flush()


if __name__ == "__main__":
    main()
