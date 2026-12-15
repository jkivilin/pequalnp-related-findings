#!/usr/bin/env python3
"""SAT search, class SC(n): n x n patterns in which every star is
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
MAXM = int(sys.argv[2]) if len(sys.argv) > 2 else 50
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

if PIVOT:
    # Schur-complement lift: pivot K at (N-1, N-1); the rest of the last row
    # and column constant (E or K); if (i, N-1) and (N-1, j) are both K then
    # (i, j) is a constant cell.  Then S = M[:-1,:-1] - M[:-1,-1] M[-1,:-1] / M[-1,-1]
    # is an (N-1) x (N-1) cell matrix with det M = M[-1,-1] * det S.
    q = N - 1
    cls.append([X(q, q, K_)])
    for j in range(q):
        cls.append([X(q, j, E_), X(q, j, K_)])
        cls.append([X(j, q, E_), X(j, q, K_)])
    for i in range(q):
        for j in range(q):
            cls.append([-X(i, q, K_), -X(q, j, K_), X(i, j, E_), X(i, j, K_)])
    if "--pivsym" in sys.argv:
        # symmetry breaking on the Schur complement S (rows/cols 0..q-1 of M):
        # a witness transversal of matching {01,23} in S is the diagonal, sorted
        # as w01 cells, w23 cells, then constant cells (E or K in M), and
        # #w01 >= #w23 >= 1 (relabel (0 2)(1 3)).
        e01, e23 = 2 + ck.EIDX[(0, 1)], 2 + ck.EIDX[(2, 3)]
        sel = []
        for a in range(1, q):
            for b in range(1, q):
                if a + b <= q and a >= b:
                    s_ = pool.id(("pdiag", a, b))
                    sel.append(s_)
                    for i in range(q):
                        if i < a:
                            cls.append([-s_, X(i, i, e01)])
                        elif i < a + b:
                            cls.append([-s_, X(i, i, e23)])
                        else:
                            cls.append([-s_, X(i, i, E_), X(i, i, K_)])
        cls.append(sel)
        print("pivot mode with Schur-complement symmetry breaking")

if "--lex" in sys.argv:
    import symlex
    print("lex-leader generators:", symlex.add_lex(cls, pool, X, N, 12, 2, None))
if "--maxocc" in sys.argv:
    rmax = int(sys.argv[sys.argv.index("--maxocc") + 1])
    for k in range(10):
        cls += CardEnc.atmost([X(r, c, 2 + k) for r in range(N) for c in range(N)], rmax,
                              vpool=pool, encoding=EncType.seqcounter).clauses
    print("each variable in at most %d cells" % rmax)

if "--minE" in sys.argv:
    kE = int(sys.argv[sys.argv.index("--minE") + 1])
    enc = CardEnc.atleast([X(r, c, E_) for r in range(N) for c in range(N)], kE,
                          vpool=pool, encoding=EncType.seqcounter)
    cls += enc.clauses
    print("requiring at least %d zero cells" % kE)

print("SC(%d): vars %d clauses %d blocks %d" % (N, pool.top, len(cls), len(blocks)), flush=True)
SOLVER = sys.argv[sys.argv.index("--solver") + 1] if "--solver" in sys.argv else "cd15"
from pysat.solvers import Solver
solver = Solver(name=SOLVER, bootstrap_with=cls)
print("solver:", SOLVER, flush=True)
if "--assume" in sys.argv:
    # validation mode: is the given matrix a model of the encoding?
    import json
    rows = json.load(open(sys.argv[sys.argv.index("--assume") + 1]))
    assum = []
    for r in range(N):
        for c in range(N):
            cell = ck.parse_cell(rows[r][c])
            l = (2 + cell[1]) if cell[0] == "v" else (E_ if cell[1] == 0 else K_)
            assum.append(X(r, c, l))
    print("assumed matrix is a model:", solver.solve(assumptions=assum))
    sys.exit(0)
rng = random.Random(12345)
t0 = time.time()
models = 0
while models < MAXM:
    if SOLVER.startswith("kissat") and models:
        solver.delete()
        solver = Solver(name=SOLVER, bootstrap_with=cls)
    sat = solver.solve()
    print("solve #%d: %s (%.1f s)" % (models, sat, time.time() - t0), flush=True)
    if not sat:
        print("UNSAT: no pattern in SC(%d) satisfies the support conditions"
              " (after %d blocked models)" % (N, models))
        break
    m = set(l for l in solver.get_model() if l > 0)
    pat = [[next(l for l in LABELS if X(r, c, l) in m) for c in range(N)] for r in range(N)]
    models += 1
    for trial in range(6):
        rows = []
        for r in range(N):
            row = []
            for c in range(N):
                l = pat[r][c]
                if l == E_:
                    row.append(0)
                elif l == K_:
                    if trial == 0:
                        row.append(1)
                    elif trial < 3:
                        row.append(rng.choice([-1, 1]))
                    else:
                        row.append(Fraction(rng.choice([-1, 1]) * rng.randint(1, 50), rng.randint(1, 7)))
                else:
                    row.append("w%d%d" % ck.EDGES[l - 2])
            rows.append(row)
        ok, lines, poly = ck.check(ck.parse_matrix(rows), verbose=False)
        if ok:
            break
    print("pattern:", ["".join("." if l == 0 else "K" if l == 1 else "abcdefghij"[l - 2]
                               for l in row) for row in pat])
    if ok:
        print("FOUND exact solution:")
        for row in rows:
            print("  ", [str(x) for x in row])
        if PIVOT:
            q = N - 1
            P_ = ck.parse_matrix(rows)
            Sm = []
            for i in range(q):
                r_ = []
                for j in range(q):
                    if P_[i][j][0] == "v":
                        r_.append(rows[i][j])
                    else:
                        r_.append(str(P_[i][j][1] - P_[i][q][1] * P_[q][j][1] / P_[q][q][1])
                                  if P_[i][q][0] == "c" and P_[q][j][0] == "c" else str(P_[i][j][1]))
                Sm.append(r_)
            ok2, _, _ = ck.check(ck.parse_matrix(Sm), verbose=False)
            print("Schur complement (%dx%d):" % (q, q), "PASS" if ok2 else "FAIL")
            for row in Sm:
                print("  ", row)
        break
    else:
        print("  cancellation failure:", [l for l in lines if not l.endswith("zero") and not l.endswith("nonzero")][:5])
        cls.append([-X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
        if not SOLVER.startswith("kissat"):
            solver.add_clause(cls[-1])
print("elapsed %.1f s" % (time.time() - t0))
