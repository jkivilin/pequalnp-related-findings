#!/usr/bin/env python3
"""Support-level positive conditions ALONE (no star condition at all):
is there an n x n pattern (cells E / K / edge labels, repeats allowed) such
that each of the 15 disjoint pairs and 10 triangles T has a permutation whose
cells are labelled in T or K and which uses every edge of T?
Same encoding and symmetry breaking as sc_sat.py / n2_sat.py.
Usage: python pos_only_sat.py N [--nosym]"""
import itertools, sys, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck
N = int(sys.argv[1])
E_, K_ = 0, 1
pool, cls = IDPool(), []
X = lambda r, c, l: pool.id(("x", r, c, l))
for r in range(N):
    for c in range(N):
        lits = [X(r, c, l) for l in range(12)]
        cls.append(lits)
        cls += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.pairwise).clauses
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
if "--nosym" not in sys.argv:
    e01, e23 = 2 + ck.EIDX[(0, 1)], 2 + ck.EIDX[(2, 3)]
    cls.append([pool.id(("y", 0, perms.index(tuple(range(N)))))])
    sel = []
    for a in range(1, N):
        for b in range(1, N):
            if a + b <= N and a >= b:
                s_ = pool.id(("diag", a, b))
                sel.append(s_)
                for i in range(N):
                    want = e01 if i < a else e23 if i < a + b else K_
                    cls.append([-s_, X(i, i, want)])
    cls.append(sel)
if "--lex" in sys.argv:
    import symlex
    print("lex-leader generators:", symlex.add_lex(cls, pool, X, N, 12, 2, None))
print("POS(%d): vars %d clauses %d" % (N, pool.top, len(cls)), flush=True)
S = Solver(name="cd15", bootstrap_with=cls)
t0 = time.time()
sat = S.solve()
print("result:", "SAT" if sat else "UNSAT", "(%.1f s)" % (time.time() - t0), flush=True)
if sat:
    m = set(l for l in S.get_model() if l > 0)
    pat = [[next(l for l in range(12) if X(r, c, l) in m) for c in range(N)] for r in range(N)]
    print(["".join("." if l == 0 else "K" if l == 1 else "abcdefghij"[l - 2] for l in row) for row in pat])
