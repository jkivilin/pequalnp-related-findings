#!/usr/bin/env python3
"""SP419: is there a De Morgan formula (binary AND/OR, negations on variables only) of depth at
most D for the parity of n variables?  Self-contained (needs python-sat).

Encoding: the complete binary tree of depth D; each of the 2^D leaves selects exactly one of the
2n literals or a constant; each internal node selects AND or OR; one value variable per node and
row. Any formula of depth <= D embeds in the complete tree (pad with constants: g AND 1, g OR 0).
Symmetry breaking, sound for parity: the root is an OR (a formula with root AND for XOR_n turns,
by De Morgan duality and negating x_1, into one with root OR of the same depth).
Usage: xdepth.py N D CAP_SECONDS OUT.jsonl [PROOF.drup]
A SAT answer is decoded and re-evaluated on all rows by plain recursion.
"""
import json, sys, threading, time
from pysat.solvers import Solver

def main():
    n, D, cap, out = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
    proof = sys.argv[5] if len(sys.argv) > 5 else None
    R = 1 << n
    NI = (1 << D) - 1                      # internal nodes 1..NI, leaves NI+1..2NI+1 (heap order)
    NL = 1 << D
    nlit = 2 * n + 2                       # literal 2i: x_i, 2i+1: NOT x_i, 2n: const 0, 2n+1: const 1
    top = [0]
    def new():
        top[0] += 1; return top[0]
    val = {(v, t): new() for v in range(1, 2 * NI + 2) for t in range(R)}
    typ = {v: new() for v in range(1, NI + 1)}                 # true = AND
    sel = {(l, j): new() for l in range(NI + 1, 2 * NI + 2) for j in range(nlit)}
    def litval(j, t):
        if j == 2 * n: return 0
        if j == 2 * n + 1: return 1
        return ((t >> (j // 2)) & 1) ^ (j & 1)
    cl = []
    for l in range(NI + 1, 2 * NI + 2):
        cl.append([sel[l, j] for j in range(nlit)])
        for j in range(nlit):
            for k in range(j + 1, nlit): cl.append([-sel[l, j], -sel[l, k]])
            for t in range(R):
                cl.append([-sel[l, j], val[l, t] if litval(j, t) else -val[l, t]])
    for v in range(1, NI + 1):
        a = typ[v]
        for t in range(R):
            x, l, r = val[v, t], val[2 * v, t], val[2 * v + 1, t]
            cl += [[-a, -l, -r, x], [-a, l, -x], [-a, r, -x], [a, -l, x], [a, -r, x], [a, l, r, -x]]
    for t in range(R):
        cl.append([val[1, t] if bin(t).count("1") & 1 else -val[1, t]])
    if D >= 1: cl.append([-typ[1]])
    t0 = time.time()
    kw = dict(name="cadical195", bootstrap_with=cl)
    if proof: kw["with_proof"] = True
    with Solver(**kw) as S:
        timer = threading.Timer(cap, lambda: S.interrupt()); timer.start()
        r = S.solve_limited(expect_interrupt=True); timer.cancel()
        rec = dict(n=n, D=D, vars=top[0], clauses=len(cl), sec=round(time.time() - t0, 1))
        if r is None: rec["result"] = "open"
        elif not r:
            rec["result"] = "UNSAT"
            if proof:
                pr = S.get_proof()
                with open(proof, "w") as f: f.write("\n".join(pr) + "\n")
                with open(proof[:-5] + ".cnf", "w") as f:
                    f.write(f"p cnf {top[0]} {len(cl)}\n")
                    for c in cl: f.write(" ".join(map(str, c)) + " 0\n")
                rec["proof_lines"] = len(pr)
        else:
            mod = set(x for x in S.get_model() if x > 0)
            leaf = {l: next(j for j in range(nlit) if sel[l, j] in mod) for l in range(NI + 1, 2 * NI + 2)}
            ty = {v: typ[v] in mod for v in range(1, NI + 1)}
            def ev(v, t):
                if v > NI: return litval(leaf[v], t)
                a, b = ev(2 * v, t), ev(2 * v + 1, t)
                return (a & b) if ty[v] else (a | b)
            assert all(ev(1, t) == (bin(t).count("1") & 1) for t in range(R)), "decoded formula wrong"
            def show(v):
                if v > NI:
                    j = leaf[v]
                    return "0" if j == 2 * n else "1" if j == 2 * n + 1 else ("~" if j & 1 else "") + f"x{j // 2 + 1}"
                return "(" + show(2 * v) + (" & " if ty[v] else " | ") + show(2 * v + 1) + ")"
            rec.update(result="SAT", formula=show(1),
                       nonconst_leaves=sum(1 for l in leaf.values() if l < 2 * n))
    with open(out, "a") as f: f.write(json.dumps(rec) + "\n")
    print({k: v for k, v in rec.items() if k != "formula"}, flush=True)

if __name__ == "__main__":
    main()
