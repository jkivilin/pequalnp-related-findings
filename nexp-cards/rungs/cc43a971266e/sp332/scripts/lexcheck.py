"""Brute-force check of symlex on 3x3 patterns over a small label set:
every orbit must keep its lex-least member, and the encoding must accept
exactly the patterns P with P <=lex g(P) for all generators."""
import itertools, random, sys
from pysat.formula import IDPool
from pysat.solvers import Solver
import checker as ck
import symlex
N, NL = 3, 12
rng = random.Random(1)
pool, cls = IDPool(), []
X = lambda r, c, l: pool.id(("x", r, c, l))
for r in range(N):
    for c in range(N):
        cls.append([X(r, c, l) for l in range(NL)])
        for a in range(NL):
            for b in range(a + 1, NL):
                cls.append([-X(r, c, a), -X(r, c, b)])
gens = symlex.add_lex(cls, pool, X, N, NL, 2, [(0, 2), (2, 3)])
S = Solver(name="cd15", bootstrap_with=cls)
def ep(pt):
    m = symlex._edge_perm(pt)
    return {l: l if l < 2 else 2 + m[l - 2] for l in range(NL)}
G = [(lambda P: [[P[c][r] for c in range(N)] for r in range(N)]),
     (lambda P: [[ep({0: 1, 1: 0})[x] for x in row] for row in P]),
     (lambda P: [[ep({2: 3, 3: 2})[x] for x in row] for row in P]),
     (lambda P: [[P[[1, 0, 2][r]][[1, 0, 2][c]] for c in range(N)] for r in range(N)])]
flat = lambda P: [x for row in P for x in row]
bad = 0
for it in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3000):
    P = [[rng.choice([0, 1, 2, 3, 4, 9]) for _ in range(N)] for _ in range(N)]
    want = all(flat(P) <= flat(g(P)) for g in G)
    got = S.solve(assumptions=[X(r, c, P[r][c]) for r in range(N) for c in range(N)])
    bad += want != got
print("generators", gens, "mismatches", bad)
