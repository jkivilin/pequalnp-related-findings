#!/usr/bin/env python3
"""One-bit-window adversary in the toy model (N = 6, r = 2, z = 2) with x sets of exactly g sites.

Generalises toyc_sat.py: G ranges over all g-subsets of the 6 x sites with rank 2, and every move a inside
G with Ha != 0 must lead to a point x1 = X + a that admits the row Y. Usage:
  toyc_sat2.py g            writes toyc_g.cnf
  toyc_sat2.py g MODEL      decodes a minisat model and checks it with the general criterion
Self-contained; run with python3 -I.
"""
import itertools, sys
g = int(sys.argv[1])
PERMS = list(itertools.permutations(range(3)))
cols = [1, 1, 2, 2, 3, 3]
def syn(v):
    s = 0
    for j in range(6):
        if v >> j & 1: s ^= cols[j]
    return s
def par(v): return ((v ^ (v >> 1)) & 1, ((v >> 2) ^ (v >> 3)) & 1, ((v >> 4) ^ (v >> 5)) & 1)
def admits_perm(p, x1, Y):
    i, j, k = p
    return par(Y)[i] != par(x1)[i] and par(Y)[j] == par(x1)[j]
GS = []
for c in itertools.combinations(range(6), g):
    if len({cols[j] for j in c}) >= 2:
        G = sum(1 << j for j in c)
        moves = []
        a = G
        while a:
            if syn(a): moves.append(a)
            a = (a - 1) & G
        GS.append((G, moves))
nv = 0
def new():
    global nv
    nv += 1
    return nv
P = [[new() for _ in PERMS] for _ in range(64)]
cl = []
for x in range(64):
    cl.append(P[x][:])
    for a in range(6):
        for b in range(a + 1, 6): cl.append([-P[x][a], -P[x][b]])
blanks = [(X, Y) for X in range(64) for Y in range(64) if syn(X) == syn(Y)]
for (X, Y) in blanks:
    aux = []
    for G, moves in GS:
        z = new(); aux.append(z)
        for m in moves:
            x1 = X ^ m
            cl.append([-z] + [P[x1][n] for n, p in enumerate(PERMS) if admits_perm(p, x1, Y)])
    cl.append(aux)
if len(sys.argv) == 2:
    with open(f"toyc_{g}.cnf", "w") as fh:
        fh.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
    print(f"g={g}: wrote toyc_{g}.cnf:", nv, "variables,", len(cl), "clauses,", len(GS), "x sets")
else:
    txt = open(sys.argv[2]).read().split()
    print(f"g={g}: solver says:", txt[0] if txt else "nothing")
    if txt and txt[0] == "SAT":
        val = {abs(int(t)): int(t) > 0 for t in txt[1:] if t != "0"}
        f = []
        for x in range(64):
            ps = [p for n, p in enumerate(PERMS) if val[P[x][n]]]
            assert len(ps) == 1
            f.append(ps[0])
        reach = [set() for _ in range(64)]
        for (X, Y) in blanks:
            ok = None
            for G, moves in GS:
                if all(admits_perm(f[X ^ m], X ^ m, Y) for m in moves): ok = moves; break
            assert ok is not None, (X, Y)
            for m in ok: reach[X ^ m].add(Y)
        Z2 = [(1 << a) | (1 << b) for a in range(6) for b in range(a + 1, 6)]
        good = all(any(all((y1 ^ Y) & Z for Y in reach[x1]) for Z in Z2)
                   for x1 in range(64) for y1 in range(64) if syn(y1) == syn(x1))
        sz = sorted(len(r) for r in reach)
        print(f"  {len(blanks)} blanks, each with an admitted x set of {g} sites; general check "
              f"(every y1 separated by a 2-set from all rows reaching x1): {good}; rows reaching x1: "
              f"min {sz[0]} max {sz[-1]} of 48")
