#!/usr/bin/env python3
"""Project 150, post 20339426: checks on regular representations of S_5 and S_6 (floating
point, tolerance 1e-8; T1 also in exact integers).

T1  3 ||(I - P_w) v||^2 = ||T_e v - T_e' v||^2 for a wedge w = (e, e').
T2  Caputo-Liggett-Richthammer and its sign twist: the least eigenvalue of sum_e (I - T_e)
    off the trivial vectors, and of sum_e (I + T_e) off the sign vectors, both equal the
    second Laplacian eigenvalue of the graph.
T3  The wedge sum: kernel of sum_w (I - P_w) = alternating invariants (dimension 2), and
    its gap is at least (lambda_2 of the line graph / 3) (gamma/m) (2 - gamma/m).
T4  The charging: wedges coloured into layers of disjoint triples, projections applied one
    by one: sum of squared steps = ||f||^2 - ||g||^2, and
    sum_w ||(I - P_w) g||^2 <= (largest number of later overlapping steps)^2 x that."""
import itertools, random, sys
import numpy as np
random.seed(1500); np.random.seed(1500)

def setup(n):
    perms = list(itertools.permutations(range(n))); idx = {p: i for i, p in enumerate(perms)}
    def op(pi):                                   # (pi v)[X] = v[pi^-1 o X]; a permutation matrix as an index array
        return np.array([idx[tuple(pi[x] for x in X)] for X in perms])
    sign = np.array([(-1) ** sum(1 for i in range(n) for j in range(i) if p[j] > p[i]) for p in perms], dtype=float)
    return perms, op, sign
def mat(a):
    M = np.zeros((len(a), len(a))); M[a, np.arange(len(a))] = 1.0; return M
def transp(n, e):
    p = list(range(n)); p[e[0]], p[e[1]] = p[e[1]], p[e[0]]; return tuple(p)

graphs = {5: {"path": [(0, 1), (1, 2), (2, 3), (3, 4)], "cycle": [(i, (i + 1) % 5) for i in range(5)],
              "star": [(0, i) for i in range(1, 5)], "K4 plus pendant": [(a, b) for a in range(4) for b in range(a + 1, 4)] + [(3, 4)]},
          6: {"K_(3,3)": [(a, 3 + b) for a in range(3) for b in range(3)],
              "prism": [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)],
              "tree": [(0, 1), (1, 2), (1, 3), (3, 4), (3, 5)]}}
tol = 1e-8
for n in (5, 6):
    perms, op, sign = setup(n); F = len(perms); one = np.ones(F)
    for name, E in graphs[n].items():
        m = len(E); T = [mat(op(transp(n, e))) for e in E]
        Lap = np.zeros((n, n))
        for a, b in E: Lap[a, a] += 1; Lap[b, b] += 1; Lap[a, b] -= 1; Lap[b, a] -= 1
        gamma = np.sort(np.linalg.eigvalsh(Lap))[1]
        wedges = [(i, j) for i in range(m) for j in range(i + 1, m) if set(E[i]) & set(E[j])]
        # T1
        v = np.array([random.randint(-5, 5) for _ in range(F)], dtype=np.int64)
        for (i, j) in wedges[:6]:
            Ti = T[i].astype(np.int64); Tj = T[j].astype(np.int64); R = Ti @ Tj
            lhs3 = 3 * v - (v + R @ v + R @ (R @ v))                 # 3 (I - P_w) v, integers
            assert int(lhs3 @ lhs3) == 3 * int((Ti @ v - Tj @ v) @ (Ti @ v - Tj @ v))
        # T2
        A = sum(np.eye(F) - t for t in T); B = sum(np.eye(F) + t for t in T)
        ea = np.sort(np.linalg.eigvalsh(A)); eb = np.sort(np.linalg.eigvalsh(B))
        assert abs(ea[0]) < tol and abs(ea[1] - gamma) < 1e-7 and abs(eb[0]) < tol and abs(eb[1] - gamma) < 1e-7
        assert np.allclose(A @ one, 0) and np.allclose(B @ sign, 0)
        # T3
        P = []
        for (i, j) in wedges:
            R = T[i] @ T[j]; P.append((np.eye(F) + R + R @ R) / 3)
        W = sum(np.eye(F) - p for p in P); ew = np.sort(np.linalg.eigvalsh(W))
        LL = np.zeros((m, m))
        for (i, j) in wedges: LL[i, i] += 1; LL[j, j] += 1; LL[i, j] -= 1; LL[j, i] -= 1
        lam = np.sort(np.linalg.eigvalsh(LL))[1]
        bound = lam / 3 * (gamma / m) * (2 - gamma / m)
        assert abs(ew[0]) < tol and abs(ew[1]) < tol and ew[2] > tol and ew[2] >= bound - 1e-9
        # T4
        triples = [frozenset(E[i]) | frozenset(E[j]) for (i, j) in wedges]
        layers = []
        for k, t in enumerate(triples):
            for Ly in layers:
                if all(not (t & triples[q]) for q in Ly): Ly.append(k); break
            else: layers.append([k])
        order = [k for Ly in layers for k in Ly]
        worst = 0.0
        for trial in range(5):
            f = np.random.randn(F); g = f.copy(); steps = []
            for k in order:
                g2 = P[k] @ g; steps.append(float((g2 - g) @ (g2 - g))); g = g2
            loss = float(f @ f - g @ g); assert abs(sum(steps) - loss) < 1e-7
            res = sum(float((g - p @ g) @ (g - p @ g)) for p in P)
            over = max(sum(1 for b in order[a + 1:] if triples[order[a]] & triples[b]) for a in range(len(order)))
            assert res <= over * over * loss + 1e-9
            worst = max(worst, res / loss)
        print(f"n = {n}, {name}: m = {m}, {len(wedges)} wedges in {len(layers)} layers; gamma = {gamma:.4f} = gap of sum(I - T_e) off trivial = gap of sum(I + T_e) off sign; "
              f"wedge-sum kernel dimension 2, gap {ew[2]:.4f} >= bound {bound:.4f}; charging ratio at most {worst:.3f} (allowed {over * over})")
