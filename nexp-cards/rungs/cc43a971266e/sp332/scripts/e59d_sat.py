#!/usr/bin/env python3
"""e59d search (5-vertex 3-colourability as a determinant) built on the
cc43 encoding.  Class SC(n) as in sc_sat.py, plus: every missing-edge set Y
not inside a star (958 sets) must give det N(1_Y) != 0, with all constant
cells equal to 1 and no zero cells (then J = all-ones has rank 1 and
e59d_check.py turns N into an (n+1) x (n+1) matrix of edge bits and
constants).  Handled by CEGAR: a failing Y blocks the Y-view of the pattern
(per cell: K / label in Y / other), on which det N(1_Y) depends.

Original sc_sat.py docstring follows.
SAT search, class SC(n): n x n patterns in which every star is
STRUCTURALLY singular (no transversal through nonzero-constant cells and
cells of that star's four variables; by Frobenius-Koenig: a p x q block
with p + q = n + 1 holding only zeros and variables of edges not at v).

Cell labels: E (constant 0), K (nonzero constant), or one of the 10 edges.
Positive conditions encoded at support level: for each of the 25 good sets
T, some permutation whose cells are all in T or K and which uses every edge
of T.  A SAT model is then checked exactly with random nonzero constants
(checker.py); a model failing only by cancellation is blocked and the
search continues (CEGAR).  UNSAT is a no-go for class SC(n).

Usage: python sc_sat.py N [max_models]
"""
import itertools
import random
import sys
import time
from fractions import Fraction

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck  # noqa: E402

N = int(sys.argv[1])
MAXM = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
PIVOT = "--pivot" in sys.argv
SYMB = "--nosym" not in sys.argv and not PIVOT
E_, K_ = 0, 1
LABELS = list(range(12))  # 0=E, 1=K, 2+k = edge k
pool = IDPool()


def X(r, c, l):
    return pool.id(("x", r, c, l))


cls = []
for r in range(N):
    for c in range(N):
        lits = [X(r, c, l) for l in LABELS]
        cls.append(lits)
        cls += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.pairwise).clauses

# stars: Frobenius-Koenig block
blocks = []
for p in range(1, N + 1):
    q = N + 1 - p
    if not 1 <= q <= N:
        continue
    for R in itertools.combinations(range(N), p):
        for Kc in itertools.combinations(range(N), q):
            blocks.append((R, Kc))
for v in range(5):
    star_labels = [2 + k for k in ck.STARS[v]]
    zs = []
    for bi, (R, Kc) in enumerate(blocks):
        z = pool.id(("z", v, bi))
        zs.append(z)
        for r in R:
            for c in Kc:
                cls.append([-z, -X(r, c, K_)])
                for l in star_labels:
                    cls.append([-z, -X(r, c, l)])
    cls.append(zs)

# positive conditions
perms = list(itertools.permutations(range(N)))
for ti, T in enumerate(ck.MATCHINGS + ck.TRIANGLES):
    allowed = [K_] + [2 + k for k in T]
    ys = []
    for pi, s in enumerate(perms):
        y = pool.id(("y", ti, pi))
        ys.append(y)
        for r in range(N):
            cls.append([-y] + [X(r, s[r], l) for l in allowed])
        for k in T:
            cls.append([-y] + [X(r, s[r], 2 + k) for r in range(N)])
    cls.append(ys)

if SYMB:
    # Symmetry breaking (valid for every pattern class closed under row and
    # column permutations and the point relabeling (0 2)(1 3)):
    # (1) permute columns so a witness transversal of matching {01,23}
    #     (index 0 of the good sets) is the main diagonal;
    # (2) conjugate by a row+column permutation (keeps the diagonal) so the
    #     diagonal reads: w01 cells, then w23 cells, then K cells;
    # (3) relabel points by (0 2)(1 3) (swaps w01, w23) so #w01 >= #w23.
    e01, e23 = 2 + ck.EIDX[(0, 1)], 2 + ck.EIDX[(2, 3)]
    assert ck.MATCHINGS[0] == frozenset((ck.EIDX[(0, 1)], ck.EIDX[(2, 3)]))
    ident = perms.index(tuple(range(N)))
    cls.append([pool.id(("y", 0, ident))])
    ab = [(a, b) for a in range(1, N) for b in range(1, N) if a + b <= N]
    good = [(a, b) for (a, b) in ab if a >= b]
    sel = []
    for (a, b) in good:
        s_ = pool.id(("diag", a, b))
        sel.append(s_)
        for i in range(N):
            want = e01 if i < a else e23 if i < a + b else K_
            cls.append([-s_, X(i, i, want)])
    cls.append(sel)


GENERIC = "--generic" in sys.argv
NOE = "--allowE" not in sys.argv and not GENERIC
rng = random.Random(4242)
if NOE:
    for r in range(N):
        for c in range(N):
            cls.append([-X(r, c, E_)])
print("e59d-SC(%d): vars %d clauses %d, zero cells %s" % (N, pool.top, len(cls), "forbidden" if NOE else "allowed"), flush=True)
from pysat.solvers import Solver
solver = Solver(name=sys.argv[sys.argv.index("--solver") + 1] if "--solver" in sys.argv else "cd15",
                bootstrap_with=cls)
YS = []
for mask in range(1 << 10):
    Y = frozenset(k for k in range(10) if mask >> k & 1)
    if not any(Y <= ck.STARS[v] for v in range(5)):
        YS.append(Y)
assert len(YS) == 958


def det01(A):
    A = [list(map(Fraction, row)) for row in A]
    n, d = len(A), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d


t0 = time.time()
models = 0
stat = {}
while models < MAXM:
    sat = solver.solve()
    if not sat:
        print("UNSAT after %d blocked models (%.1f s)" % (models, time.time() - t0), flush=True)
        break
    m = set(l for l in solver.get_model() if l > 0)
    pat = [[next(l for l in LABELS if X(r, c, l) in m) for c in range(N)] for r in range(N)]
    models += 1
    def kval(r, c, cs):
        return cs[r][c] if GENERIC else 1

    cs1 = [[rng.randint(1, 10 ** 6) * rng.choice((-1, 1)) for _ in range(N)] for _ in range(N)]
    cs2 = [[rng.randint(1, 10 ** 6) * rng.choice((-1, 1)) for _ in range(N)] for _ in range(N)]
    fails = []
    for Y in YS:
        def mat(cs):
            return [[kval(r, c, cs) if pat[r][c] == K_ else 1 if (pat[r][c] >= 2 and pat[r][c] - 2 in Y) else 0
                     for c in range(N)] for r in range(N)]
        if det01(mat(cs1)) == 0 and (not GENERIC or det01(mat(cs2)) == 0):
            fails.append(Y)
        elif GENERIC and det01(mat(cs1)) == 0:
            cs1 = cs2
    stat[len(fails)] = stat.get(len(fails), 0) + 1
    if models % 5 == 1 or not fails:
        print("model %d: %d failing Y (%.1f s) hist-min %d" % (models, len(fails), time.time() - t0, min(stat)), flush=True)
    if not fails:
        code = "abcdefghij"
        rows = [[(cs1[r][c] if GENERIC else 1) if l == K_ else 0 if l == E_ else "w%d%d" % ck.EDGES[l - 2]
                 for c, l in enumerate(row)] for r, row in enumerate(pat)]
        print("FOUND:", rows, flush=True)
        import json
        json.dump(rows, open("solutions/e59d_N%d%s.json" % (N, "g" if GENERIC else ""), "w"))
        break
    for Y in fails:
        cl = []
        for r in range(N):
            for c in range(N):
                l = pat[r][c]
                cls_ = 1 if l == K_ else 2 if (l >= 2 and l - 2 in Y) else 0
                other = [ll for ll in LABELS
                         if (1 if ll == K_ else 2 if (ll >= 2 and ll - 2 in Y) else 0) != cls_]
                cl += [X(r, c, ll) for ll in other]
        solver.add_clause(cl)
