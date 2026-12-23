#!/usr/bin/env python3
"""SP464: is there a De Morgan formula (binary AND/OR, negations on variables) with EXACTLY B literal leaves for a
function given by its truth table? No depth restriction (unlike the complete-tree encoders). Self-contained.

A formula with at most B leaves can be padded to exactly B (replace a leaf x by (x AND x)), so "exactly B" decides
"at most B". Encoding: nodes 1..N, N = 2B - 1, node 1 the root; each node is a leaf (one literal) or a gate with a
left child i + 1 (preorder numbering) and a right child j >= i + 2; every node except the root has exactly one parent.
Then the graph is a binary tree with exactly B leaves, and every formula tree has such a numbering (its preorder).
Extra rule (fsynth3): the right child of a gate is not a gate of the same type; every formula can be brought to this form
by rotating chains of equal gates to the left, without changing the number of leaves. One value variable per node and input row.
Usage: fsynth3.py HEX N_INPUTS B OUT.jsonl     (bit t of HEX = value on the input with x_(i+1) = bit i of t)
A SAT answer is decoded to a formula string and re-evaluated on all rows.
"""
import json, sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def main():
    TT, n, B, out = int(sys.argv[1], 16), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    R = 1 << n; N = 2 * B - 1; nl = 2 * n
    top = [0]
    def new():
        top[0] += 1; return top[0]
    leaf = {i: new() for i in range(1, N + 1)}
    typ = {i: new() for i in range(1, N + 1)}                      # true = AND (gates only)
    lit = {(i, j): new() for i in range(1, N + 1) for j in range(nl)}
    Rc = {(i, j): new() for i in range(1, N + 1) for j in range(i + 2, N + 1)}
    val = {(i, t): new() for i in range(1, N + 1) for t in range(R)}
    rv = {(i, t): new() for i in range(1, N + 1) for t in range(R)}
    cl = []
    litval = lambda j, t: ((t >> (j // 2)) & 1) ^ (j & 1)
    # PREORDER numbering: the left child of a gate i is node i + 1; its right child is some j >= i + 2
    for i in range(1, N + 1):
        lits = [lit[i, j] for j in range(nl)]
        cl.append([-leaf[i]] + lits)
        for a_ in range(nl):
            cl.append([leaf[i], -lits[a_]])
            for b_ in range(a_ + 1, nl): cl.append([-lits[a_], -lits[b_]])
            for t in range(R): cl.append([-lits[a_], val[i, t] if litval(a_, t) else -val[i, t]])
        rs = [Rc[i, j] for j in range(i + 2, N + 1)]
        for x in rs: cl.append([-leaf[i], -x])
        if rs:
            cl.append([leaf[i]] + rs)
            for a_ in range(len(rs)):
                for b_ in range(a_ + 1, len(rs)): cl.append([-rs[a_], -rs[b_]])
        else:
            cl.append([leaf[i]])                                    # the last two nodes must be leaves
        for j in range(i + 2, N + 1):
            for t in range(R):
                cl += [[-Rc[i, j], -rv[i, t], val[j, t]], [-Rc[i, j], rv[i, t], -val[j, t]]]
            # associativity normal form: the right child of a gate is never a gate of the same type
            # (g1 op (g2 op g3) is rewritten as (g1 op g2) op g3, which keeps the number of leaves)
            cl += [[-Rc[i, j], leaf[j], -typ[i], -typ[j]], [-Rc[i, j], leaf[j], typ[i], typ[j]]]
        if i + 1 <= N:
            a = typ[i]
            for t in range(R):
                x, l, r = val[i, t], val[i + 1, t], rv[i, t]
                g = leaf[i]
                cl += [[g, -a, -l, -r, x], [g, -a, l, -x], [g, -a, r, -x], [g, a, -l, x], [g, a, -r, x], [g, a, l, r, -x]]
    for j in range(2, N + 1):
        # parent of j: node j - 1 through its left edge if j - 1 is a gate; otherwise exactly one right edge into j
        ps = [Rc[i, j] for i in range(1, j - 1)]
        for x in ps: cl.append([leaf[j - 1], -x])                   # j - 1 a gate: no right edge into j
        cl.append([-leaf[j - 1]] + ps)                              # j - 1 a leaf: some right edge into j
        for a_ in range(len(ps)):
            for b_ in range(a_ + 1, len(ps)): cl.append([-ps[a_], -ps[b_]])
    for t in range(R): cl.append([val[1, t] if (TT >> t) & 1 else -val[1, t]])
    t0 = time.time()
    with Solver(name="cadical153", bootstrap_with=cl) as S:
        res = S.solve(); model = set(l for l in S.get_model() if l > 0) if res else None
    rec = dict(tt="%x" % TT, n=n, B=B, vars=top[0], clauses=len(cl), sec=round(time.time() - t0, 1), result="SAT" if res else "UNSAT")
    if res:
        def build(i):
            if leaf[i] in model:
                j = [j for j in range(nl) if lit[i, j] in model][0]; return ('l', j)
            r = [j for j in range(i + 2, N + 1) if Rc[i, j] in model][0]
            return ('&' if typ[i] in model else '|', build(i + 1), build(r))
        def ev(T, t): return litval(T[1], t) if T[0] == 'l' else ((ev(T[1], t) & ev(T[2], t)) if T[0] == '&' else (ev(T[1], t) | ev(T[2], t)))
        def show(T): return (("~" if T[1] & 1 else "") + "x%d" % (T[1] // 2 + 1)) if T[0] == 'l' else "(%s %s %s)" % (show(T[1]), T[0], show(T[2]))
        def nleaves(T): return 1 if T[0] == 'l' else nleaves(T[1]) + nleaves(T[2])
        T = build(1)
        assert all(ev(T, t) == (TT >> t) & 1 for t in range(R)) and nleaves(T) == B
        rec["formula"] = show(T)
    open(out, "a").write(json.dumps(rec) + "\n")
    print(json.dumps({k: rec[k] for k in rec if k != "formula"}))
main()
