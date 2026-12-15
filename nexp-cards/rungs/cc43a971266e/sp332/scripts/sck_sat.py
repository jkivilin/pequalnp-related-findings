#!/usr/bin/env python3
"""Constructive SAT search (class SCK(n)): constants restricted to the palette
{+1, -1} (labels P, N) or 0 (E).  Each star restriction must be singular for
one of these reasons:
  - structural: a Frobenius-Koenig zero block (p + q = n + 1);
  - two columns i < j equal (kernel e_i - e_j) or opposite (kernel e_i + e_j)
    in the star's restriction;
  - two rows equal or opposite (left kernel).
In the restriction, a cell shows: 0 (E or a variable not at v), +1, -1, or
its star-v variable.  Equal: same shown value in every row (column).
Opposite: shown values negatives (a variable cell cannot be negated, so only
0/0, +1/-1, -1/+1).
Positive conditions at support level as in sc_sat.py; models are checked
exactly (checker.py), cancellation failures blocked.
Usage: python sck_sat.py N [max_models] [--maxocc r]
"""
import itertools
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck  # noqa: E402

N = int(sys.argv[1])
MAXM = int(sys.argv[2]) if len(sys.argv) > 2 and not sys.argv[2].startswith("-") else 100
E_, P_, N_ = 0, 1, 2
ED = 3  # edge k -> label 3 + k
LABELS = list(range(13))
pool = IDPool()
cls = []


def X(r, c, l):
    return pool.id(("x", r, c, l))


for r in range(N):
    for c in range(N):
        lits = [X(r, c, l) for l in LABELS]
        cls.append(lits)
        cls += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.pairwise).clauses

blocks = []
for p in range(1, N + 1):
    q = N + 1 - p
    if 1 <= q <= N:
        for R in itertools.combinations(range(N), p):
            for Kc in itertools.combinations(range(N), q):
                blocks.append((R, Kc))

for v in range(5):
    sv = [ED + k for k in sorted(ck.STARS[v])]
    other = [E_] + [ED + k for k in range(10) if (ED + k) not in sv]
    shown = {"0": other, "P": [P_], "N": [N_]}
    for e in sv:
        shown["e%d" % e] = [e]
    reasons = []
    for bi, (R, Kc) in enumerate(blocks):
        z = pool.id(("fk", v, bi))
        reasons.append(z)
        for r in R:
            for c in Kc:
                for l in [P_, N_] + sv:
                    cls.append([-z, -X(r, c, l)])

    def same_shown(z, a, b):
        # z -> cells a and b show the same value
        for key, labs in shown.items():
            # if a shows key then b shows key
            for la in labs:
                cls.append([-z, -X(*a, la)] + [X(*b, lb) for lb in labs])

    def opp_shown(z, a, b):
        # z -> a, b show opposite values: 0/0, P/N, N/P
        for la in sv:
            cls.append([-z, -X(*a, la)])
            cls.append([-z, -X(*b, la)])
        for la in other:
            cls.append([-z, -X(*a, la)] + [X(*b, lb) for lb in other])
        cls.append([-z, -X(*a, P_), X(*b, N_)])
        cls.append([-z, -X(*a, N_), X(*b, P_)])

    for i, j in itertools.combinations(range(N), 2):
        for kind in ("ceq", "copp", "req", "ropp"):
            z = pool.id((kind, v, i, j))
            reasons.append(z)
            for t in range(N):
                a, b = ((t, i), (t, j)) if kind[0] == "c" else ((i, t), (j, t))
                (same_shown if kind.endswith("eq") else opp_shown)(z, a, b)
    cls.append(reasons)

perms = list(itertools.permutations(range(N)))
for ti, T in enumerate(ck.MATCHINGS + ck.TRIANGLES):
    allowed = [P_, N_] + [ED + k for k in T]
    ys = []
    for pi, s in enumerate(perms):
        y = pool.id(("y", ti, pi))
        ys.append(y)
        for r in range(N):
            cls.append([-y] + [X(r, s[r], l) for l in allowed])
        for k in T:
            cls.append([-y] + [X(r, s[r], ED + k) for r in range(N)])
    cls.append(ys)

# Necessary: no good set T may be killed by the same mechanisms, i.e. in the
# T-view (cells show 0, +1, -1 or their T-variable) no two rows/columns are
# equal or opposite.
for ti, T in enumerate(ck.MATCHINGS + ck.TRIANGLES):
    tl = [ED + k for k in sorted(T)]
    oth = [E_] + [ED + k for k in range(10) if (ED + k) not in tl]
    keys = [oth, [P_], [N_]] + [[e] for e in tl]
    for i, j in itertools.combinations(range(N), 2):
        for kind in ("ceq", "copp", "req", "ropp"):
            ds = []
            for t in range(N):
                a, b = ((t, i), (t, j)) if kind[0] == "c" else ((i, t), (j, t))
                d = pool.id(("dT", ti, kind, i, j, t))
                ds.append(d)
                if kind.endswith("eq"):
                    for labs in keys:
                        for la in labs:
                            for lb in labs:
                                cls.append([-d, -X(*a, la), -X(*b, lb)])
                else:
                    for la in oth:
                        for lb in oth:
                            cls.append([-d, -X(*a, la), -X(*b, lb)])
                    cls.append([-d, -X(*a, P_), -X(*b, N_)])
                    cls.append([-d, -X(*a, N_), -X(*b, P_)])
            cls.append(ds)

e01, e23 = ED + ck.EIDX[(0, 1)], ED + ck.EIDX[(2, 3)]
ident = perms.index(tuple(range(N)))
cls.append([pool.id(("y", 0, ident))])
sel = []
for a in range(1, N):
    for b in range(1, N):
        if a + b <= N and a >= b:
            s_ = pool.id(("diag", a, b))
            sel.append(s_)
            for i in range(N):
                if i < a:
                    cls.append([-s_, X(i, i, e01)])
                elif i < a + b:
                    cls.append([-s_, X(i, i, e23)])
                else:
                    cls.append([-s_, X(i, i, P_), X(i, i, N_)])
cls.append(sel)
if "--maxocc" in sys.argv:
    rmax = int(sys.argv[sys.argv.index("--maxocc") + 1])
    for k in range(10):
        cls += CardEnc.atmost([X(r, c, ED + k) for r in range(N) for c in range(N)], rmax,
                              vpool=pool, encoding=EncType.seqcounter).clauses

print("SCK(%d): vars %d clauses %d" % (N, pool.top, len(cls)), flush=True)
solver = Solver(name="cd15", bootstrap_with=cls)
t0 = time.time()
models = 0
while models < MAXM:
    sat = solver.solve()
    print("solve #%d: %s (%.1f s)" % (models, sat, time.time() - t0), flush=True)
    if not sat:
        print("UNSAT: no pattern in SCK(%d) (after %d blocked models)" % (N, models))
        break
    m = set(l for l in solver.get_model() if l > 0)
    pat = [[next(l for l in LABELS if X(r, c, l) in m) for c in range(N)] for r in range(N)]
    models += 1
    rows = [[0 if l == E_ else 1 if l == P_ else -1 if l == N_ else "w%d%d" % ck.EDGES[l - ED]
             for l in row] for row in pat]
    ok, lines, _ = ck.check(ck.parse_matrix(rows), verbose=False)
    print("pattern:", rows, flush=True)
    if ok:
        print("FOUND exact solution:", rows, flush=True)
        break
    print("  fails:", [l for l in lines if l.endswith("ZERO") or "NONZERO" in l][:4], flush=True)
    solver.add_clause([-X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
print("elapsed %.1f s" % (time.time() - t0))
