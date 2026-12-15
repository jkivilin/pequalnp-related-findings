"""Support-level consequences of rank C = N-1 (C = constant part, cells K).

adj(C) = u w^T with C u = 0 and w^T C = 0; the coefficient of t in
det(C + t P_e) is w^T P_e u, which must vanish since every single edge lies in
a star.  With I = supp(w), J = supp(u), both nonempty:
  - each row meets J in 0 or >= 2 K cells   (C u = 0),
  - each column meets I in 0 or >= 2 K cells (w^T C = 0),
  - each edge label has 0 or >= 2 cells in I x J.
(A single nonzero term cannot cancel.)  Route suggested by the planner.
"""
import itertools


def add_rank_full(cls, pool, X, N, K_, labels_edges):
    I = [pool.id(("rkI", i)) for i in range(N)]
    J = [pool.id(("rkJ", j)) for j in range(N)]
    cls.append(I)
    cls.append(J)

    def not_exactly_one(lits):
        for a in lits:
            cls.append([-a] + [b for b in lits if b != a])

    def conj(name, x, y, z=None):
        a = pool.id(name)
        cls.append([-a, x])
        cls.append([-a, y])
        if z is None:
            cls.append([a, -x, -y])
        else:
            cls.append([-a, z])
            cls.append([a, -x, -y, -z])
        return a

    for r in range(N):
        not_exactly_one([conj(("rkR", r, c), J[c], X(r, c, K_)) for c in range(N)])
    for c in range(N):
        not_exactly_one([conj(("rkC", r, c), I[r], X(r, c, K_)) for r in range(N)])
    for l in labels_edges:
        not_exactly_one([conj(("rkE", l, r, c), I[r], J[c], X(r, c, l))
                         for r in range(N) for c in range(N)])
    return I, J


def brute(pat, N, K_, labels_edges):
    subsets = [s for k in range(1, N + 1) for s in itertools.combinations(range(N), k)]
    for I in subsets:
        for J in subsets:
            if any(sum(pat[r][c] == K_ for c in J) == 1 for r in range(N)):
                continue
            if any(sum(pat[r][c] == K_ for r in I) == 1 for c in range(N)):
                continue
            if any(sum(pat[r][c] == l for r in I for c in J) == 1 for l in labels_edges):
                continue
            return True
    return False
