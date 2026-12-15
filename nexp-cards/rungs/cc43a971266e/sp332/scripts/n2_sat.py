#!/usr/bin/env python3
"""SAT search over ALL n x n patterns (repeats allowed, cancellation allowed),
with a necessary condition for the star identities instead of structural
singularity.

Pattern: each cell is E (constant 0), K (nonzero rational constant) or one
of the 10 edge variables.  For star v let G_v = cells labelled K or with an
edge at v; the restriction det|star(v) is the signed sum over permutations
sigma inside G_v of  prod(K-cell constants) * monomial(sigma), where
monomial(sigma) = product of the variable labels on sigma.

N2 (necessary): if some sigma inside G_v has a monomial m that no other
permutation inside G_v has, the coefficient of m is +-(product of nonzero
constants) != 0, so det|star(v) is not the zero polynomial.  Hence in a
solution every permutation inside G_v shares its monomial with another one.

Positive conditions as in sc_sat.py (support level, necessary).
Symmetry breaking as in sc_sat.py.  UNSAT => no n x n solution at all.

Usage: python n2_sat.py N [max_models] [--minE k]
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
MAXM = int(sys.argv[2]) if len(sys.argv) > 2 and not sys.argv[2].startswith("-") else 20
E_, K_ = 0, 1
LABELS = list(range(12))
pool = IDPool()


def X(r, c, l):
    return pool.id(("x", r, c, l))


cls = []
for r in range(N):
    for c in range(N):
        lits = [X(r, c, l) for l in LABELS]
        cls.append(lits)
        cls += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.pairwise).clauses

perms = list(itertools.permutations(range(N)))
TRUE = "T"
# --formal: class FC = every star restriction vanishes for indeterminate
# constants.  Necessary (FN2): each permutation inside G_v has a partner of
# opposite sign with the same monomial and the same constant-cell set.
FORMAL = "--formal" in sys.argv
# --gen a,b: these stars use plain N2 (value-dependent cancellation allowed),
# the others FN2.  WLOG choices compatible with the symmetry breaking:
# one general star -> {4}; two -> {0,2} (the relabeling (0 2)(1 3) keeps both).
# --n2star: for general stars use N2*: the partner has opposite sign or
# differs from sigma in a constant cell (necessary, see DONE.md).
N2STAR = "--n2star" in sys.argv
GEN = set(int(x) for x in sys.argv[sys.argv.index("--gen") + 1].split(",")) if "--gen" in sys.argv else set()


def exact_counter(lits, tag):
    """Unary counter: returns {k: var} with var <-> (at least k of lits true)."""
    prev = {}
    for j, lit in enumerate(lits, 1):
        cur = {}
        for k in range(1, j + 1):
            y = pool.id(tag + (j, k))
            A = prev.get(k)
            B = TRUE if k == 1 else prev[k - 1]
            if A is not None:
                cls.append([-A, y])
            if B is TRUE:
                cls.append([-lit, y])
                cls.append([-y, lit] + ([A] if A is not None else []))
            else:
                cls.append([-B, -lit, y])
                cls.append([-y, B] + ([A] if A is not None else []))
                cls.append([-y, lit] + ([A] if A is not None else []))
            cur[k] = y
        prev = cur
    return prev

# ---- star condition N2 ----
for v in range(5):
    sv = [2 + k for k in sorted(ck.STARS[v])]
    allowed = [K_] + sv
    inG = {}
    for r in range(N):
        for c in range(N):
            a = pool.id(("inG", v, r, c))
            inG[r, c] = a
            # a <-> OR allowed labels
            cls.append([-a] + [X(r, c, l) for l in allowed])
            for l in allowed:
                cls.append([a, -X(r, c, l)])
    g = {}
    cnt = {}
    for pi, s in enumerate(perms):
        gv = pool.id(("g", v, pi))
        g[pi] = gv
        cells = [inG[r, s[r]] for r in range(N)]
        for a in cells:
            cls.append([-gv, a])
        cls.append([gv] + [-a for a in cells])
        # exact unary counts of each star label on sigma: cnt[k] <-> (#l >= k)
        for l in sv:
            cnt[pi, l] = exact_counter([X(r, s[r], l) for r in range(N)], ("cnt", v, pi, l))
    # partner variables for unordered pairs
    partners = {pi: [] for pi in range(len(perms))}
    for pi, pj in itertools.combinations(range(len(perms)), 2):
        fv = FORMAL and v not in GEN
        if fv and ck.perm_sign(perms[pi]) == ck.perm_sign(perms[pj]):
            continue
        p = pool.id(("pair", v, pi, pj))
        if not fv and N2STAR and ck.perm_sign(perms[pi]) == ck.perm_sign(perms[pj]):
            diff = [r for r in range(N) if perms[pi][r] != perms[pj][r]]
            cls.append([-p] + [X(r, perms[pi][r], K_) for r in diff]
                       + [X(r, perms[pj][r], K_) for r in diff])
        if fv:
            # same constant-cell set: the cells where sigma and sigma' differ
            # are variable cells (not K)
            for r in range(N):
                if perms[pi][r] != perms[pj][r]:
                    cls.append([-p, -X(r, perms[pi][r], K_)])
                    cls.append([-p, -X(r, perms[pj][r], K_)])
        cls.append([-p, g[pi]])
        cls.append([-p, g[pj]])
        for l in sv:
            for k in range(1, N + 1):
                a, b = cnt[pi, l][k], cnt[pj, l][k]
                cls.append([-p, -a, b])
                cls.append([-p, a, -b])
        partners[pi].append(p)
        partners[pj].append(p)
    for pi in range(len(perms)):
        cls.append([-g[pi]] + partners[pi])

# ---- positive conditions ----
for ti, T in enumerate([] if "--nopos" in sys.argv else ck.MATCHINGS + ck.TRIANGLES):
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

# ---- symmetry breaking (see sc_sat.py) ----
e01, e23 = 2 + ck.EIDX[(0, 1)], 2 + ck.EIDX[(2, 3)]
assert ck.MATCHINGS[0] == frozenset((ck.EIDX[(0, 1)], ck.EIDX[(2, 3)]))
if "--nosym" not in sys.argv and "--nopos" not in sys.argv:
    ident = perms.index(tuple(range(N)))
    cls.append([pool.id(("y", 0, ident))])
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
    if "--cube" in sys.argv:
        ca, cb = (int(x) for x in sys.argv[sys.argv.index("--cube") + 1].split(","))
        cls.append([pool.id(("diag", ca, cb))])
        print("cube: diagonal = %d x w01, %d x w23, rest K" % (ca, cb))
if "--lex" in sys.argv:
    import symlex
    blocks = None
    if "--cube" in sys.argv:
        blocks = [(0, ca), (ca, ca + cb), (ca + cb, N)]
    print("lex-leader generators:", symlex.add_lex(cls, pool, X, N, 12, 2, blocks))
if "--rank4" in sys.argv:
    import rank4
    rank4.add_rank_full(cls, pool, X, N, K_, list(range(2, 12)))
    print("case rank C = N-1: support consequences of C u = 0, w^T C = 0, w^T P_e u = 0")
if "--maxocc" in sys.argv:
    rmax = int(sys.argv[sys.argv.index("--maxocc") + 1])
    for k in range(10):
        cls += CardEnc.atmost([X(r, c, 2 + k) for r in range(N) for c in range(N)], rmax,
                              vpool=pool, encoding=EncType.seqcounter).clauses
    print("each variable in at most %d cells" % rmax)
if "--minE" in sys.argv:
    kE = int(sys.argv[sys.argv.index("--minE") + 1])
    cls += CardEnc.atleast([X(r, c, E_) for r in range(N) for c in range(N)], kE,
                           vpool=pool, encoding=EncType.seqcounter).clauses

print("N2(%d): vars %d clauses %d" % (N, pool.top, len(cls)), flush=True)
SOLVER = sys.argv[sys.argv.index("--solver") + 1] if "--solver" in sys.argv else "cd15"
from pysat.solvers import Solver
solver = Solver(name=SOLVER, bootstrap_with=cls)
print("solver:", SOLVER, flush=True)
INCREMENTAL = not SOLVER.startswith("kissat")
extra = []


def addc(cl):
    """Add a blocking clause; non-incremental solvers are rebuilt before the next solve."""
    extra.append(cl)
    if INCREMENTAL:
        solver.add_clause(cl)
if "--validate" in sys.argv:
    # compare the encoding with a brute-force N2 check on random patterns
    def n2_brute(pat):
        for v in range(5):
            sv = set(2 + k for k in ck.STARS[v])
            ins = [s_ for s_ in perms
                   if all(pat[r][s_[r]] == K_ or pat[r][s_[r]] in sv for r in range(N))]
            for s_ in ins:
                m1 = sorted(pat[r][s_[r]] for r in range(N) if pat[r][s_[r]] != K_)
                ok_ = False
                for t_ in ins:
                    if t_ == s_:
                        continue
                    if sorted(pat[r][t_[r]] for r in range(N) if pat[r][t_[r]] != K_) != m1:
                        continue
                    if N2STAR and not FORMAL and ck.perm_sign(t_) == ck.perm_sign(s_):
                        if not any(s_[r] != t_[r] and (pat[r][s_[r]] == K_ or pat[r][t_[r]] == K_)
                                   for r in range(N)):
                            continue
                    if FORMAL:
                        if ck.perm_sign(t_) == ck.perm_sign(s_):
                            continue
                        if any(s_[r] != t_[r] and (pat[r][s_[r]] == K_ or pat[r][t_[r]] == K_)
                               for r in range(N)):
                            continue
                    ok_ = True
                    break
                if not ok_:
                    return False
        return True
    rng = random.Random(5)
    agree = tally = 0
    stats = {True: 0, False: 0}
    for it in range(int(sys.argv[sys.argv.index("--validate") + 1])):
        # biased random patterns so that both outcomes occur
        pz = rng.random()
        if (FORMAL or N2STAR) and it % 2:
            # rows built from few labels so that formal partners exist
            base = [(E_ if rng.random() < pz else K_ if rng.random() < 0.2 else
                     2 + rng.choice(sorted(ck.STARS[rng.randrange(5)]))) for c in range(N)]
            pat = [[(base[c] if rng.random() < 0.8 else E_) for c in range(N)] for r in range(N)]
        else:
            pat = [[(E_ if rng.random() < pz else K_ if rng.random() < 0.3 else
                     2 + rng.choice(sorted(ck.STARS[rng.randrange(5)])))
                    for c in range(N)] for r in range(N)]
        want = n2_brute(pat)
        got = solver.solve(assumptions=[X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
        stats[want] += 1
        agree += want == got
        tally += 1
    print("validate: %d/%d agree; brute-force N2 true %d, false %d" % (agree, tally, stats[True], stats[False]))
    sys.exit(0)
if "--assume" in sys.argv:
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

rng = random.Random(7)
t0 = time.time()
models = 0
while models < MAXM:
    if not INCREMENTAL and extra:
        solver.delete()
        solver = Solver(name=SOLVER, bootstrap_with=cls + extra)
    sat = solver.solve()
    print("solve #%d: %s (%.1f s)" % (models, sat, time.time() - t0), flush=True)
    if not sat:
        print("UNSAT: no %dx%d pattern meets the positive support conditions and N2"
              " (after %d blocked models)" % (N, N, models))
        break
    m = set(l for l in solver.get_model() if l > 0)
    pat = [[next(l for l in LABELS if X(r, c, l) in m) for c in range(N)] for r in range(N)]
    models += 1
    print("pattern:", ["".join("." if l == 0 else "K" if l == 1 else "abcdefghij"[l - 2]
                               for l in row) for row in pat], flush=True)
    if "--cegar" not in sys.argv:
        addc([-X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
        continue
    # CEGAR: exact algebra on subsets of stars, smallest first.  If the star
    # identities of a star set W have no solution with nonzero constants, the
    # pattern's W-view (each cell classed K / edge of a star in W / other)
    # already fixes those identities, so every pattern with that view is
    # excluded: block the view.
    import alg_check as ac
    import sympy as sp_
    blocked = False
    eqs_by_star = {}
    kc = [(r, c) for r in range(N) for c in range(N) if pat[r][c] == K_]
    for v in range(5):
        ks, kc2, eqs = ac.star_equations(pat, stars=[v])
        assert kc2 == kc
        eqs_by_star[v] = [f for (_, _, f) in eqs]
    zsym = sp_.Symbol("z")
    prodk = sp_.Mul(*ks) if ks else sp_.Integer(1)
    if FORMAL:
        bad = [v for v in range(5) if eqs_by_star[v] and v not in GEN]
        if bad:
            v = bad[0]
            labs = set(2 + k for k in ck.STARS[v])
            clause = []
            for r in range(N):
                for c in range(N):
                    l = pat[r][c]
                    if l == K_ or l in labs:
                        clause.append(-X(r, c, l))
                    else:
                        clause += [X(r, c, K_)] + [X(r, c, e) for e in sorted(labs)]
            addc(clause)
            print("  star %d not formally zero; view blocked" % v, flush=True)
            continue
        if GEN and any(eqs_by_star[v] for v in GEN):
            # general stars: exact algebra on subsets of GEN
            gb = None
            for size in range(1, len(GEN) + 1):
                for W in itertools.combinations(sorted(GEN), size):
                    polys = [f for v in W for f in eqs_by_star[v]]
                    if any(len(sp_.Add.make_args(f)) == 1 for f in polys):
                        gb = (W, "single-term coefficient")
                    else:
                        G = sp_.groebner(polys + [zsym * prodk - 1], *(list(ks) + [zsym]),
                                         order="grevlex", domain="QQ")
                        if list(G.exprs) == [1]:
                            gb = (W, "Groebner {1}")
                    if gb:
                        break
                if gb:
                    break
            if gb:
                W, reason = gb
                labs = set(2 + k for v in W for k in ck.STARS[v])
                clause = []
                for r in range(N):
                    for c in range(N):
                        l = pat[r][c]
                        if l == K_ or l in labs:
                            clause.append(-X(r, c, l))
                        else:
                            clause += [X(r, c, K_)] + [X(r, c, e) for e in sorted(labs)]
                addc(clause)
                print("  general stars %s infeasible (%s); view blocked" % (W, reason), flush=True)
                continue
            print("  SURVIVOR (formal stars zero, general-star identities solvable):", pat, flush=True)
            with open("logs/gen_survivors.txt", "a") as fh:
                fh.write(repr(pat) + "\n")
            addc([-X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
            continue
        rows = [[0 if l == E_ else "w%d%d" % ck.EDGES[l - 2] if l >= 2 else 1 for l in row] for row in pat]
        import random as _r
        rr = _r.Random(models)
        found = False
        for trial in range(20):
            rows2 = [[(rr.choice([-3, -2, -1, 1, 2, 3, 5, 7]) if x == 1 else x) for x in row] for row in rows]
            ok, _, _ = ck.check(ck.parse_matrix(rows2), verbose=False)
            if ok:
                print("FOUND exact solution (formal class):", rows2, flush=True)
                found = True
                break
        if found:
            break
        dead = ac.formal_dead_sets(pat)
        if not dead:
            print("  UNDECIDED: formal stars OK, every good set has a formally nonzero"
                  " coefficient, but 20 random constant choices failed", flush=True)
        else:
            print("  formal stars OK but %d good sets have only formally-zero coefficients;"
                  " pattern excluded exactly" % len(dead), flush=True)
        with open("logs/fn2_positive_fail.txt", "a") as fh:
            fh.write(repr(pat) + "\n")
        addc([-X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
        continue
    for size in range(1, 6):
        for W in itertools.combinations(range(5), size):
            polys = [f for v in W for f in eqs_by_star[v]]
            if size == 1 and any(len(sp_.Add.make_args(f)) == 1 for f in polys):
                reason = "single-term coefficient"
            else:
                G = sp_.groebner(polys + [zsym * prodk - 1], *(list(ks) + [zsym]),
                                 order="grevlex", domain="QQ")
                reason = "Groebner {1}" if list(G.exprs) == [1] else None
            if reason:
                labs = set(2 + k for v in W for k in ck.STARS[v])
                clause = []
                for r in range(N):
                    for c in range(N):
                        l = pat[r][c]
                        if l == K_ or l in labs:
                            clause.append(-X(r, c, l))
                        else:
                            clause += [X(r, c, K_)] + [X(r, c, e) for e in sorted(labs)]
                addc(clause)
                print("  stars %s infeasible (%s); view blocked" % (W, reason), flush=True)
                blocked = True
                break
        if blocked:
            break
    if not blocked:
        print("  SURVIVOR (star identities solvable): needs positive-condition analysis:",
              pat, flush=True)
        with open("logs/n2_survivors.txt", "a") as fh:
            fh.write(repr(pat) + "\n")
        addc([-X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
print("elapsed %.1f s" % (time.time() - t0))
