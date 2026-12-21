#!/usr/bin/env python3
"""SP398: the sp368 test for pigeonhole variants and clique-colouring (q = 2).

For a CNF F, S_F is the parity system with one equation per clause: the XOR of the clause's
variables equals parity(falsifying assignment) + 1. F is a sub-formula of CNF(S_F).
Reported per instance (exact GF(2) arithmetic, rows as Python integers):
  vars, clauses, distinct equations, rank, dim = vars - rank (dim V = 2^dim),
  consistent (is S_F solvable), |W| (variables whose unit vector is in the row space),
  F_W (clauses with all variables in W) satisfiable or not (PySAT, exact),
  loc = size (2 or 3) of the smallest inconsistent set of equations if one of size <= 3
  exists; irr = number of irreducible equations (no proper non-empty subset of the support
  has its indicator in the row space); irr3 = number of inconsistent triples made of
  irreducible equations only (the hypothesis of NOTES Proposition 1; each triple counted
  once).
Self-contained; needs python-sat only for the F_W test.
"""
import itertools, sys
from pysat.solvers import Cadical153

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

def system(F):
    eqs = {}
    for cl in F:
        mask = 0
        for lit in cl: mask |= 1 << (abs(lit) - 1)
        # falsifying assignment sets positive literals to 0 and negative ones to 1
        beta = (sum(1 for lit in cl if lit < 0) + 1) & 1
        eqs.setdefault(mask, set()).add(beta)
    return eqs

def analyse(name, nvar, F):
    eqs = system(F)
    clash = any(len(b) > 1 for b in eqs.values())
    rows = [(m, min(b)) for m, b in eqs.items()]
    # elimination on (mask, beta) pairs; pivot = highest set bit
    piv = {}
    consistent = not clash
    for m, b in rows:
        while m:
            h = m.bit_length() - 1
            if h in piv:
                pm, pb = piv[h]; m ^= pm; b ^= pb
            else:
                piv[h] = (m, b); break
        else:
            if b: consistent = False
    rank = len(piv)
    def in_span(m):
        while m:
            h = m.bit_length() - 1
            if h not in piv: return False
            m ^= piv[h][0]
        return True
    W = {e for e in range(nvar) if in_span(1 << e)}
    FW = [cl for cl in F if all(abs(l) - 1 in W for l in cl)]
    # F itself is unsatisfiable by counting in every family here; the solver is only run as
    # a control on small instances (pigeonhole formulas are exponentially hard for it).
    fsat = None
    if nvar <= 30:
        with Cadical153(bootstrap_with=F) as s: fsat = s.solve()
    if not FW:
        fw = 'SAT(empty)'
    elif len(FW) == len(F):
        fw = '=F:UNSAT'
    elif nvar <= 30 or len(FW) <= 2000:
        with Cadical153(bootstrap_with=FW) as s: fw = 'SAT' if s.solve() else 'UNSAT'
    else:
        fw = 'not run'
    # smallest inconsistent set of at most 3 equations
    locinc = 2 if clash else None
    if locinc is None:
        d = dict(rows)
        ms = list(d)
        for i in range(len(ms)):
            for j in range(i + 1, len(ms)):
                x = ms[i] ^ ms[j]
                if x in d and d[x] != d[ms[i]] ^ d[ms[j]]:
                    locinc = 3; break
            if locinc: break
    # irreducible equations: no proper non-empty subset of the support has its indicator in
    # the row space; then find an inconsistent triple made of irreducible equations only
    def irreducible(m):
        bits = [1 << k for k in range(m.bit_length()) if (m >> k) & 1]
        assert len(bits) <= 14, 'support too large for the subset enumeration'
        for r in range(1, 2 ** len(bits) - 1):
            a = 0
            for t, b in enumerate(bits):
                if (r >> t) & 1: a |= b
            if in_span(a): return False
        return True
    d = dict(rows)
    irr = [m for m in d if irreducible(m)]
    irrset = set(irr)
    tri = 0
    for x in range(len(irr)):
        for y in range(x + 1, len(irr)):
            z = irr[x] ^ irr[y]
            if z in irrset and z > irr[y] and d[z] != d[irr[x]] ^ d[irr[y]]:
                tri += 1
    print(f"{name:26s} {nvar:5d} {len(F):6d} {len(rows):6d} {rank:5d} {nvar - rank:4d} "
          f"{'yes' if consistent else 'NO':4s} {len(W):5d} {fw:11s} {str(locinc):5s} {len(irr):5d} {tri:7d} "
          f"{'-' if fsat is None else 'SAT' if fsat else 'UNSAT'}")
    return dict(name=name, nvar=nvar, rank=rank, W=len(W), consistent=consistent, fw=fw,
                locinc=locinc, tri=tri, fsat=fsat, irr=len(irr))

print(f"{'instance':26s} {'vars':>5s} {'cls':>6s} {'eqs':>6s} {'rank':>5s} {'dim':>4s} "
      f"{'cons':4s} {'|W|':>5s} {'F_W':11s} {'loc':5s} {'irr':>5s} {'irr3':>7s} F")
res = []
for m, n in [(3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (9, 8), (13, 12), (8, 4), (12, 5)]:
    res.append(analyse(f"PHP({m},{n})", *php(m, n)))
for m, n in [(4, 3), (5, 4), (6, 5), (7, 6), (9, 8), (10, 9)]:
    res.append(analyse(f"FPHP({m},{n})", *php(m, n, functional=True)))
for m, n in [(4, 3), (5, 4), (6, 5), (7, 6), (9, 8)]:
    res.append(analyse(f"onto-PHP({m},{n})", *php(m, n, onto=True)))
for m, n in [(4, 3), (5, 4), (6, 5), (7, 6), (9, 8), (10, 9)]:
    res.append(analyse(f"onto-FPHP({m},{n})", *php(m, n, functional=True, onto=True)))
for m, l in [(3, 1), (5, 2), (9, 3), (17, 4), (33, 5)]:
    res.append(analyse(f"bitPHP({m},{l})", *bitphp(m, l)))
for nv, k, c in [(4, 3, 2), (5, 3, 2), (5, 4, 3), (6, 4, 3), (7, 4, 3), (7, 5, 4), (8, 5, 4)]:
    res.append(analyse(f"cliquecol({nv},{k},{c})", *cliquecol(nv, k, c)))
# controls: every instance is unsatisfiable; W test on a case known by hand
assert all(r['fsat'] is not True for r in res), "an instance is satisfiable"
r0 = analyse("control PHP(3,1)", *php(3, 1))        # one hole: pigeon rows are unit vectors
assert r0['W'] == 3 and r0['fw'] == '=F:UNSAT' and r0['fsat'] is False and r0['irr'] == 3
r1 = [r for r in res if r['name'] == 'PHP(3,2)'][0]   # by hand: W empty, 2 hole triangles
assert r1['W'] == 0 and r1['tri'] == 2 and r1['rank'] == 5
print("controls OK")
