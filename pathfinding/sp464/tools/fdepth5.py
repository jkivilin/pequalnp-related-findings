#!/usr/bin/env python3
"""SP425: least depth of a De Morgan formula (binary AND/OR, negations on variables only) for a
small symmetric function. Generalizes sp419's xdepth.py; self-contained (needs python-sat).

Encoding: the complete binary tree of depth D; each leaf selects a literal or a constant; each
internal node selects AND or OR; one value variable per node and row. Any formula of depth
<= D embeds in the complete tree (pad with g AND 1).
Root: ROOT = free (no restriction), or (a restriction that is sound only when stated):
  - "or" for parity (duality plus negating one variable) and for self-dual functions such as
    majority of an odd number of inputs (exchanging AND and OR and the constants 0 and 1 in a formula
    for a self-dual f, literals unchanged, gives a formula for f again).
Usage: fdepth3.py FUNC N D ROOT OUT.jsonl [PROOF.drup] [--order]   (limit time with timeout(1))
       --order: SP428's child-order symmetry breaking (see the comment in the code)
       --cnf FILE: write the DIMACS instance with its sha256 and do not solve
       FUNC: par | maj | thr:K | mod3:R | exact:K | sym:V (V = values by Hamming weight 0..N) | tt:HEX (truth table; use without --sym)     ROOT: free | or | and
A SAT answer is decoded and re-evaluated on all rows by plain recursion.
"""
import json, sys, time
from pysat.solvers import Solver

def main():
    func, n, D, root, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
    proof = sys.argv[6] if len(sys.argv) > 6 and not sys.argv[6].startswith("--") else None
    wt = lambda t: bin(t).count("1")
    if func == "par": tgt = lambda t: wt(t) & 1
    elif func == "maj": tgt = lambda t: 1 if 2 * wt(t) > n else 0
    elif func.startswith("thr:"): tgt = lambda t: 1 if wt(t) >= int(func[4:]) else 0
    elif func.startswith("mod3:"): tgt = lambda t: 1 if wt(t) % 3 == int(func[5:]) else 0
    elif func.startswith("exact:"): tgt = lambda t: 1 if wt(t) == int(func[6:]) else 0
    elif func.startswith("sym:"):
        assert len(func) == 4 + n + 1 and set(func[4:]) <= set("01")
        tgt = lambda t: int(func[4 + wt(t)])
    elif func.startswith("tt:"):
        # arbitrary function: hex truth table, bit t of the number = value on the input whose bit i is x_(i+1)
        TT = int(func[3:], 16); assert TT < (1 << (1 << n))
        tgt = lambda t: (TT >> t) & 1
    else: raise SystemExit("unknown function")
    assert root in ("free", "or", "and")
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
    if "--order" in sys.argv:
        # children of every gate in lexicographic order of their value vectors (row 0 first):
        # sound because AND and OR are commutative, so the two subtrees of any gate may be
        # exchanged, bottom-up, until left <= right holds everywhere
        for v in range(1, NI + 1):
            e = new()
            cl.append([e])
            for t in range(R):
                l, r = val[2 * v, t], val[2 * v + 1, t]
                cl.append([-e, -l, r])
                if t + 1 < R:
                    e2 = new()
                    cl += [[-e, l, r, e2], [-e, -l, -r, e2]]
                    e = e2
    if "--sym" in sys.argv:
        # for a SYMMETRIC target: the key of an assignment is the sequence of value vectors of nodes 2, 3, ..., 7 (heap
        # order, rows in increasing order); exchanging input variables i and i+1 maps formulas for f to formulas for f
        # and permutes the rows of every value vector. Require key <= key of the exchanged formula for every adjacent
        # pair. Sound together with --order: both are "not larger than the image" conditions for one key order (the
        # child order compares the same vectors in the same heap order), so an assignment minimising the full key over
        # all child exchanges and variable permutations satisfies all of them.
        assert all(tgt(t) == tgt(t ^ (3 << i)) for i in range(n - 1) for t in range(R) if ((t >> i) & 3) in (1, 2))
        nodes = [v for v in range(2, 8) if v <= 2 * NI + 1]
        for i in range(n - 1):
            e = new(); cl.append([e])
            for v in nodes:
                for t in range(R):
                    if ((t >> i) & 3) not in (1, 2): continue
                    a, b = val[v, t], val[v, t ^ (3 << i)]
                    cl.append([-e, -a, b])
                    e2 = new()
                    cl += [[-e, a, b, e2], [-e, -a, -b, e2]]
                    e = e2
    for t in range(R):
        cl.append([val[1, t] if tgt(t) else -val[1, t]])
    if D >= 1 and root == "or": cl.append([-typ[1]])
    if D >= 1 and root == "and": cl.append([typ[1]])
    if "--cnf" in sys.argv:
        # write the instance and stop (the proof is produced and checked elsewhere)
        import hashlib
        text = f"p cnf {top[0]} {len(cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cl)
        path = sys.argv[sys.argv.index("--cnf") + 1]
        open(path, "w").write(text)
        print(json.dumps(dict(func=func, n=n, D=D, root=root, order=("--order" in sys.argv), sym=("--sym" in sys.argv), cnf=path,
                              vars=top[0], clauses=len(cl), sha256=hashlib.sha256(text.encode()).hexdigest())))
        return
    t0 = time.time()
    kw = dict(name="cadical195", bootstrap_with=cl)
    if proof: kw["with_proof"] = True
    with Solver(**kw) as S:
        r = S.solve()
        rec = dict(func=func, n=n, D=D, root=root, order=("--order" in sys.argv), sym=("--sym" in sys.argv), vars=top[0], clauses=len(cl), sec=round(time.time() - t0, 1))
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
            assert all(ev(1, t) == tgt(t) for t in range(R)), "decoded formula wrong"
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
