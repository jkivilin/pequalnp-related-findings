#!/usr/bin/env python3
"""Exact toy model of card 4c6a93b952a3 with one palette and a general adversary (side project 291).

N = 6 sites per side, H with columns 01,01,10,10,11,11 (r = 2), one colour. The adversary chooses for every
blank (X, Y) an x set G of exactly g sites with rank 2, and for every blank (x1, y1) a set Z of exactly z
tagged y sites. A pair exists iff some blank (X2, Y2), move a inside G(X2, Y2) with Ha != 0 and blank
(X2 + a, y1) have Z(X2 + a, y1) disjoint from supp(y1 + Y2). The CNF is satisfiable iff a pair-free
adversary exists. Usage:
  toy_sat.py g z          writes toy_g_z.cnf
  toy_sat.py g z MODEL    decodes a minisat model and re-checks it directly
Self-contained; run with python3 -I.
"""
import itertools, sys
g, z = int(sys.argv[1]), int(sys.argv[2])
cols = [1, 1, 2, 2, 3, 3]
def syn(v):
    s = 0
    for j in range(6):
        if v >> j & 1: s ^= cols[j]
    return s
S = [syn(v) for v in range(64)]
GS = []
for c in itertools.combinations(range(6), g):
    if len({cols[j] for j in c}) >= 2:
        G = sum(1 << j for j in c)
        moves = []
        a = G
        while a:
            if S[a]: moves.append(a)
            a = (a - 1) & G
        GS.append((G, moves))
ZS = [sum(1 << j for j in c) for c in itertools.combinations(range(6), z)]
nv = 0
def new():
    global nv
    nv += 1
    return nv
blanks = [(X, Y) for X in range(64) for Y in range(64) if S[X] == S[Y]]
R = {}                                   # R[(x1, Y)]: row Y reaches x1
for x1 in range(64):
    for Y in range(64):
        if S[x1] != S[Y]: R[(x1, Y)] = new()
cl = []
choice = {}
for (X, Y) in blanks:
    aux = []
    for G, moves in GS:
        v = new(); aux.append(v)
        for m in moves: cl.append([-v, R[(X ^ m, Y)]])
    choice[(X, Y)] = aux
    cl.append(aux)
sep = {}
for (x1, y1) in blanks:
    aux = []
    for Z in ZS:
        v = new(); aux.append(v)
        for Y in range(64):
            if S[Y] != S[x1] and (Y ^ y1) & Z == 0: cl.append([-v, -R[(x1, Y)]])
    sep[(x1, y1)] = aux
    cl.append(aux)
if len(sys.argv) == 3:
    with open(f"toy_{g}_{z}.cnf", "w") as fh:
        fh.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
    print(f"g={g} z={z}: wrote toy_{g}_{z}.cnf: {nv} variables, {len(cl)} clauses")
else:
    txt = open(sys.argv[3]).read().split()
    print(f"g={g} z={z}: solver says:", txt[0] if txt else "nothing")
    if txt and txt[0] == "SAT":
        val = {abs(int(t)): int(t) > 0 for t in txt[1:] if t != "0"}
        Gof = {b: next(GS[n] for n, v in enumerate(choice[b]) if val[v]) for b in blanks}
        Zof = {b: next(ZS[n] for n, v in enumerate(sep[b]) if val[v]) for b in blanks}
        pairs = 0
        for (X2, Y2) in blanks:
            for m in Gof[(X2, Y2)][1]:
                x1 = X2 ^ m
                for y1 in range(64):
                    if S[y1] == S[x1] and Zof[(x1, y1)] & (y1 ^ Y2) == 0: pairs += 1
        reach = [len({Y2 for (X2, Y2) in blanks for m in Gof[(X2, Y2)][1] if X2 ^ m == x1}) for x1 in range(64)]
        print(f"  direct re-check: pairs found = {pairs} (0 means the adversary is pair-free); "
              f"rows reaching x1: min {min(reach)} max {max(reach)} of 48")
