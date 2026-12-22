#!/usr/bin/env python3
"""SP416: the generalized obstruction test for shift-type local evaluations with a class vector
(q = 2), for the instances of sp398.

Setting (sp398 NOTES): F a CNF, S_F its clause-wise parity system, R its row space. If a class
basis vector v[c] lies in U, the X-words that return to the class of c act on it by signs chi,
and chi is multiplicative; so chi is a character of R (on vectors of small support), i.e.
chi(B) = (-1)^(y.B) for an assignment y. NOTES Proposition 2: for every clause C with variable
set S and falsifying assignment alpha_C, chi must DIFFER from alpha_C on some vector of
R_S = {B in R : supp B inside S}.
A character defined on all of R with that property for ALL clauses would satisfy F, so for an
unsatisfiable F none exists: the global question is vacuous. What matters is LOCAL: chi is only
defined, and only multiplicative, on words of length at most D. This script therefore looks for
a SMALL set of clauses (an unsatisfiable core of the condition system) and reports
  core = the number of clauses in it,
  |Z|  = the number of variables in the supports of the R_S over the core clauses, and
  Dneed = the sum of the weights of the basis vectors of those R_S (always >= |Z|).
chi is multiplicative on a, b whenever |a|, |b| and |a xor b| are all at most D, so for D >= |Z|
it is a character of the row-space vectors supported in Z and no class basis vector can lie
in U. |Z| is a sufficient degree, not the least one (the PHP triangle has |Z| = 3 and needs 2).
Exact GF(2) elimination; the existence question by SAT (python-sat), with any model re-checked
directly. Self-contained.
"""
import itertools, sys
from pysat.solvers import Cadical153, Glucose4

def php(m, n, functional=False, onto=False):
    v = lambda i, j: i * n + j + 1
    F = [[v(i, j) for j in range(n)] for i in range(m)]
    for j in range(n):
        for i, k in itertools.combinations(range(m), 2):
            F.append([-v(i, j), -v(k, j)])
    if functional:
        for i in range(m):
            for j, k in itertools.combinations(range(n), 2):
                F.append([-v(i, j), -v(i, k)])
    if onto:
        for j in range(n):
            F.append([v(i, j) for i in range(m)])
    return m * n, F

def bitphp(m, l):
    v = lambda i, b: i * l + b + 1
    F = []
    for i, k in itertools.combinations(range(m), 2):
        for h in range(2 ** l):
            cl = []
            for b in range(l):
                s = 1 if (h >> b) & 1 else -1
                cl += [-s * v(i, b), -s * v(k, b)]   # forbid bits_i = h and bits_k = h
            F.append(cl)
    return m * l, F

def cliquecol(nv, k, c):
    """k-clique and (c)-colouring of a graph on nv vertices; unsatisfiable when k > c."""
    idx = {}
    def var(*key):
        if key not in idx: idx[key] = len(idx) + 1
        return idx[key]
    F = []
    for a in range(k):
        F.append([var('q', a, v) for v in range(nv)])
        for u, v in itertools.combinations(range(nv), 2):
            F.append([-var('q', a, u), -var('q', a, v)])
    for v in range(nv):
        for a, b in itertools.combinations(range(k), 2):
            F.append([-var('q', a, v), -var('q', b, v)])
    for a, b in itertools.permutations(range(k), 2):
        for u, v in itertools.combinations(range(nv), 2):
            F.append([-var('q', a, u), -var('q', b, v), var('p', u, v)])
    for v in range(nv):
        F.append([var('r', v, t) for t in range(c)])
    for u, v in itertools.combinations(range(nv), 2):
        for t in range(c):
            F.append([-var('p', u, v), -var('r', u, t), -var('r', v, t)])
    return len(idx), F


def rowspace_basis(masks):
    piv = {}
    for m in masks:
        while m:
            h = m.bit_length() - 1
            if h in piv: m ^= piv[h]
            else: piv[h] = m; break
    return list(piv.values())

def restrict_basis(basis, smask, nvar):
    """Basis of {v in span(basis) : supp v inside smask}: eliminate the outside coordinates first."""
    out_bits = [e for e in range(nvar) if not (smask >> e) & 1]
    rows = list(basis); piv = []
    for e in out_bits:
        idx = next((k for k, r in enumerate(rows) if (r >> e) & 1), None)
        if idx is None: continue
        p = rows.pop(idx); piv.append(p)
        rows = [r ^ p if (r >> e) & 1 else r for r in rows]
    rows = [r for r in rows if r]
    assert all(r & ~smask == 0 for r in rows)
    return rowspace_basis(rows)

TRIES = int(sys.argv[1]) if len(sys.argv) > 1 else 1

def analyse(name, nvar, F):
    masks = []
    for cl in F:
        m = 0
        for l in cl: m |= 1 << (abs(l) - 1)
        masks.append(m)
    basis = rowspace_basis(set(masks))
    cnf, top = [], nvar
    per_clause, sels = [], []
    for cl, m in zip(F, masks):
        alpha = 0
        for l in cl:
            if l < 0: alpha |= 1 << (abs(l) - 1)
        rs = restrict_basis(basis, m, nvar)
        assert rs
        diffs = []
        for b in rs:
            bits = [e + 1 for e in range(nvar) if (b >> e) & 1]
            par_alpha = bin(alpha & b).count("1") & 1
            cur = bits[0]
            for v in bits[1:]:
                top += 1; x = top
                cnf += [[-x, cur, v], [-x, -cur, -v], [x, -cur, v], [x, cur, -v]]
                cur = x
            diffs.append(-cur if par_alpha else cur)
        top += 1; sel = top
        cnf.append([-sel] + diffs)          # the condition of this clause, switched on by sel
        per_clause.append((rs, alpha, len(cl)))
        sels.append(sel)
    with Glucose4(bootstrap_with=cnf) as s:
        assert not s.solve(assumptions=sels), "global character exists: F would be satisfiable"
        core = set(s.get_core())
        # greedy minimization of the core, from several random orders; keep the smallest
        import random
        rng = random.Random(416)
        best = None
        for attempt in range(TRIES):
            cur = set(core)
            order = sorted(cur); rng.shuffle(order)
            for x in order:
                trial = [c for c in cur if c != x]
                if not s.solve(assumptions=trial):
                    got = s.get_core()
                    cur = set(got) if got else set(trial)
            assert not s.solve(assumptions=sorted(cur))
            if best is None or len(cur) < len(best): best = cur
        core = best
    idx = [k for k, sl in enumerate(sels) if sl in core]
    dneed = sum(bin(b).count("1") for k in idx for b in per_clause[k][0])
    zmask = 0
    for k in idx:
        for b in per_clause[k][0]: zmask |= b
    zsize = bin(zmask).count("1")
    wmax = max(per_clause[k][2] for k in idx)
    dims = sorted(len(per_clause[k][0]) for k in idx)
    print(f"{name:20s} vars {nvar:4d} clauses {len(F):5d} rank {len(basis):4d} | core {len(idx):3d} "
          f"clauses, widths <= {wmax}, dim R_S in core {dims[0]}..{dims[-1]}, Dneed {dneed}, |Z| {zsize}")
    return len(idx), dneed, zsize

res = {}
for m, n in [(3, 2), (4, 3), (5, 4), (7, 6), (8, 4)]:
    res[f"PHP({m},{n})"] = analyse(f"PHP({m},{n})", *php(m, n))
for m, n in [(4, 3), (5, 4), (6, 5), (7, 6)]:
    res[f"FPHP({m},{n})"] = analyse(f"FPHP({m},{n})", *php(m, n, functional=True))
for m, n in [(4, 3), (5, 4), (6, 5)]:
    res[f"onto-PHP({m},{n})"] = analyse(f"onto-PHP({m},{n})", *php(m, n, onto=True))
for m, l in [(3, 1), (5, 2), (9, 3)]:
    res[f"bitPHP({m},{l})"] = analyse(f"bitPHP({m},{l})", *bitphp(m, l))
for nv, k, c in [(4, 3, 2), (5, 3, 2), (5, 4, 3), (6, 4, 3), (7, 4, 3), (7, 5, 4), (8, 5, 4)]:
    res[f"cliquecol({nv},{k},{c})"] = analyse(f"cliquecol({nv},{k},{c})", *cliquecol(nv, k, c))
# control: for PHP the hole triangle is a core of 3 clauses with Dneed 6 (sp398 Proposition 1)
assert res["PHP(3,2)"] == (3, 6, 3) and res["PHP(5,4)"] == (3, 6, 3), res["PHP(3,2)"]
print("controls OK (PHP: core = one hole triangle, 3 clauses, Dneed 6)")
