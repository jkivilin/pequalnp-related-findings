#!/usr/bin/env python3
"""SP466: write the De Morgan depth instance for a 6-variable function as DIMACS. Pure Python, no solver, no imports beyond the standard library.
The instance is satisfiable iff the function (64-bit truth table HEX, bit t = value on the input whose bit i is x_(i+1)) has a formula over binary AND / OR with
literals x_i, NOT x_i and constants at the leaves, of depth at most DEPTH. Encoding: the complete binary tree of that depth (heap order: internal nodes 1..2^D - 1,
leaves 2^D..2^(D+1) - 1); per leaf a one-hot selector over the 14 leaf labels; per internal node a type bit (true = AND); one value variable per node and input row;
the child-order rule (left value vector <= right value vector, rows in increasing order), which is sound because AND and OR are commutative.
The clause generation is the same as in tools/t07_stage.py (function solve with mono = False).
Usage: gen_t07_cnf.py HEX DEPTH OUTFILE      prints one line: HEX DEPTH variables clauses sha256(OUTFILE)"""
import sys, hashlib
def clauses(TT, n, D, mono=False):
    R = 1 << n; NI = (1 << D) - 1; nlit = 2 * n + 2
    top = [0]
    def new():
        top[0] += 1; return top[0]
    val = {(v, t): new() for v in range(1, 2 * NI + 2) for t in range(R)}
    typ = {v: new() for v in range(1, NI + 1)}
    sel = {(l, j): new() for l in range(NI + 1, 2 * NI + 2) for j in range(nlit)}
    def litval(j, t):
        if j == 2 * n: return 0
        if j == 2 * n + 1: return 1
        return ((t >> (j // 2)) & 1) ^ (j & 1)
    cl = []
    for l in range(NI + 1, 2 * NI + 2):
        cl.append([sel[l, j] for j in range(nlit)])
        for j in range(nlit):
            if mono and j < 2 * n and (j & 1): cl.append([-sel[l, j]])
            for k in range(j + 1, nlit): cl.append([-sel[l, j], -sel[l, k]])
            for t in range(R): cl.append([-sel[l, j], val[l, t] if litval(j, t) else -val[l, t]])
    for v in range(1, NI + 1):
        a = typ[v]
        for t in range(R):
            x, l, r = val[v, t], val[2 * v, t], val[2 * v + 1, t]
            cl += [[-a, -l, -r, x], [-a, l, -x], [-a, r, -x], [a, -l, x], [a, -r, x], [a, l, r, -x]]
        e = new(); cl.append([e])
        for t in range(R):
            l, r = val[2 * v, t], val[2 * v + 1, t]
            cl.append([-e, -l, r])
            if t + 1 < R:
                e2 = new(); cl += [[-e, l, r, e2], [-e, -l, -r, e2]]; e = e2
    for t in range(R): cl.append([val[1, t] if (TT >> t) & 1 else -val[1, t]])
    return top[0], cl
if __name__ == "__main__":
    hx, D, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    nv, cl = clauses(int(hx, 16), 6, D)
    with open(out, "w") as fh:
        fh.write("p cnf %d %d\n" % (nv, len(cl)))
        for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
    print(hx, D, nv, len(cl), hashlib.sha256(open(out, "rb").read()).hexdigest())
