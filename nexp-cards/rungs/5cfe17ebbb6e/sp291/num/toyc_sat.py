#!/usr/bin/env python3
"""CNF for the one-bit-window adversary in the toy model (N = 6, r = 2, z = 2); see toyc_exact.py.

Writes toyc.cnf (DIMACS). Variables: P[x][p] for the 6 permutations p = (i, j, k) at point x, I[x][t] and
J[x][t] (implied by P), and one auxiliary per (X, kind, pair of sites). With a second argument (a minisat
model file) it decodes the assignment and checks T1 and T2 for all X, then the general criterion
(every y1 separated by a 2-set of y sites from all rows reaching x1). Self-contained; run with python3 -I.
"""
import itertools, sys
PERMS = list(itertools.permutations(range(3)))
PAIRS = [(a, b) for a in range(6) for b in range(a + 1, 6) if a // 2 != b // 2]
nv = 0
def new():
    global nv
    nv += 1
    return nv
P = [[new() for _ in PERMS] for _ in range(64)]
I = [[new() for _ in range(3)] for _ in range(64)]
J = [[new() for _ in range(3)] for _ in range(64)]
cl = []
for x in range(64):
    cl.append(P[x][:])
    for a in range(6):
        for b in range(a + 1, 6): cl.append([-P[x][a], -P[x][b]])
    for t in range(3):
        cl.append([-I[x][t]] + [P[x][n] for n, p in enumerate(PERMS) if p[0] == t])
        cl.append([-J[x][t]] + [P[x][n] for n, p in enumerate(PERMS) if p[1] == t])
# implied by counting (see toyc_exact2.py): I and J are exact, and each diagonal of a window-t 4-cycle holds at
# most one point with i = t and at most one with j = t
for x in range(64):
    for n_, p in enumerate(PERMS):
        cl.append([-P[x][n_], I[x][p[0]]]); cl.append([-P[x][n_], J[x][p[1]]])
for t in range(3):
    for x in range(64):
        y = x ^ (3 << (2 * t))
        if x < y:
            cl.append([-I[x][t], -I[y][t]]); cl.append([-J[x][t], -J[y][t]])
for X in range(64):
    for kind in (1, 2):
        A, B = (I, J) if kind == 1 else (J, I)
        aux = []
        for a, b in PAIRS:
            u, v = a // 2, b // 2
            w = 3 - u - v
            z = new(); aux.append(z)
            cl.append([-z, A[X ^ (1 << a)][u]])
            cl.append([-z, A[X ^ (1 << b)][v]])
            cl.append([-z, B[X ^ (1 << a) ^ (1 << b)][w]])
        cl.append(aux)
if len(sys.argv) == 1:
    with open("toyc.cnf", "w") as fh:
        fh.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
    print("wrote toyc.cnf:", nv, "variables,", len(cl), "clauses")
else:
    txt = open(sys.argv[1]).read().split()
    print("solver says:", txt[0])
    if txt[0] == "SAT":
        val = {abs(int(t)): int(t) > 0 for t in txt[1:] if t != "0"}
        f = []
        for x in range(64):
            ps = [p for n, p in enumerate(PERMS) if val[P[x][n]]]
            assert len(ps) == 1
            f.append(ps[0])
        cols = [1, 1, 2, 2, 3, 3]
        def syn(v):
            s = 0
            for j in range(6):
                if v >> j & 1: s ^= cols[j]
            return s
        def par(v): return ((v ^ (v >> 1)) & 1, ((v >> 2) ^ (v >> 3)) & 1, ((v >> 4) ^ (v >> 5)) & 1)
        def admits(x1, Y):
            i, j, k = f[x1]
            return par(Y)[i] != par(x1)[i] and par(Y)[j] == par(x1)[j]
        reach = [set() for _ in range(64)]
        nb = 0
        for X in range(64):
            for Y in range(64):
                if syn(X) != syn(Y): continue
                nb += 1
                g = None
                for a, b in PAIRS:
                    ms = (1 << a, 1 << b, (1 << a) | (1 << b))
                    if all(admits(X ^ m, Y) for m in ms): g = ms; break
                assert g is not None, (X, Y)
                for m in g: reach[X ^ m].add(Y)
        Z2 = [(1 << a) | (1 << b) for a in range(6) for b in range(a + 1, 6)]
        ok = all(any(all((y1 ^ Y) & Z for Y in reach[x1]) for Z in Z2)
                 for x1 in range(64) for y1 in range(64) if syn(y1) == syn(x1))
        print("blanks:", nb, "each has an x set of two sites of rank 2 whose three moves are admitted")
        print("general check (every y1 separated by a 2-set from all rows reaching x1):", ok)
        sz = sorted(len(r) for r in reach)
        print("rows reaching x1: min", sz[0], "max", sz[-1], "of 48")
        print("assignment (i,j,k) per x1:", f)
