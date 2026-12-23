#!/usr/bin/env python3
"""SP463: least depth of a HAZARD-FREE De Morgan formula (binary AND/OR, negations on variables only) for a
small function. Self-contained (needs python-sat).

Hazard-freeness (Kleene logic): inputs range over {0, 1, u}^n; a formula is hazard-free for f if on every
ternary input a whose resolutions (all ways to replace u by 0 or 1) agree on f, it evaluates to that value.
Encoding: complete binary tree of depth D; per node and ternary row two bits P ("definitely 1") and
Q ("definitely 0"); AND: P = Pl & Pr, Q = Ql | Qr; OR dually; a literal x_i has P = [a_i = 1], Q = [a_i = 0].
The root is constrained on ALL ternary rows: (P, Q) = (1, 0), (0, 1) or (0, 0) according to the resolutions.
With MODE = plain only the Boolean rows are used (ordinary De Morgan depth), as a cross-check.
Usage: hfdepth3.py FUNC N D MODE OUT.jsonl [--order] [--cnf FILE]     FUNC: mux | maj | par | sym:V | tt:HEX (bit t = value on the input with x_(i+1) = bit i of t)     MODE: hf | plain
A SAT answer is decoded and re-evaluated on all ternary rows by plain recursion.
"""
import itertools, json, sys, time
from pysat.solvers import Solver

def main():
    func, n, D, mode, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
    wt = lambda x: sum(x)
    if func == "mux": assert n == 3; f = lambda x: x[1] if x[0] else x[2]
    elif func == "maj": f = lambda x: 1 if 2 * wt(x) > n else 0
    elif func == "par": f = lambda x: wt(x) & 1
    elif func.startswith("sym:"):
        assert len(func) == 5 + n; f = lambda x: int(func[4 + wt(x)])
    elif func.startswith("tt:"):
        TT = int(func[3:], 16); f = lambda x: (TT >> sum(b << i for i, b in enumerate(x))) & 1
    else: raise SystemExit("unknown function")
    def want(a):            # a in {0,1,2}^n, 2 = u; returns 1, 0 or 2 (resolutions disagree)
        us = [i for i in range(n) if a[i] == 2]
        vals = set()
        for bits in itertools.product((0, 1), repeat=len(us)):
            x = list(a)
            for i, b in zip(us, bits): x[i] = b
            vals.add(f(x))
        return vals.pop() if len(vals) == 1 else 2
    rows = [a for a in itertools.product((0, 1, 2), repeat=n) if mode == "hf" or 2 not in a]
    NI = (1 << D) - 1; nlit = 2 * n + 2
    top = [0]
    def new():
        top[0] += 1; return top[0]
    P = {(v, r): new() for v in range(1, 2 * NI + 2) for r in range(len(rows))}
    Q = {(v, r): new() for v in range(1, 2 * NI + 2) for r in range(len(rows))}
    typ = {v: new() for v in range(1, NI + 1)}                       # true = AND
    sel = {(l, j): new() for l in range(NI + 1, 2 * NI + 2) for j in range(nlit)}
    def litpq(j, a):
        if j == 2 * n: return (0, 1)
        if j == 2 * n + 1: return (1, 0)
        x = a[j // 2]
        p, q = int(x == 1), int(x == 0)
        return (q, p) if j & 1 else (p, q)
    cl = []
    for l in range(NI + 1, 2 * NI + 2):
        cl.append([sel[l, j] for j in range(nlit)])
        for j in range(nlit):
            for k in range(j + 1, nlit): cl.append([-sel[l, j], -sel[l, k]])
            for r, a in enumerate(rows):
                p, q = litpq(j, a)
                cl.append([-sel[l, j], P[l, r] if p else -P[l, r]])
                cl.append([-sel[l, j], Q[l, r] if q else -Q[l, r]])
    def AND(x, l, r, g):    # under guard literal g: x <-> l & r
        return [[-g, -l, -r, x], [-g, l, -x], [-g, r, -x]]
    def OR(x, l, r, g):
        return [[-g, l, r, -x], [-g, -l, x], [-g, -r, x]]
    for v in range(1, NI + 1):
        a = typ[v]
        for r in range(len(rows)):
            cl += AND(P[v, r], P[2 * v, r], P[2 * v + 1, r], a) + OR(Q[v, r], Q[2 * v, r], Q[2 * v + 1, r], a)
            cl += OR(P[v, r], P[2 * v, r], P[2 * v + 1, r], -a) + AND(Q[v, r], Q[2 * v, r], Q[2 * v + 1, r], -a)
    if "--order" in sys.argv:
        # children of every gate in lexicographic order of their value vectors, where the vector of a node is
        # (P on row 0, Q on row 0, P on row 1, Q on row 1, ...): sound because Kleene AND and OR are commutative,
        # so the two subtrees of any gate may be exchanged, bottom-up, until left <= right holds everywhere
        for v in range(1, NI + 1):
            seq = []
            for r in range(len(rows)):
                seq += [(P[2 * v, r], P[2 * v + 1, r]), (Q[2 * v, r], Q[2 * v + 1, r])]
            e = new(); cl.append([e])
            for k, (l, rr) in enumerate(seq):
                cl.append([-e, -l, rr])
                if k + 1 < len(seq):
                    e2 = new()
                    cl += [[-e, l, rr, e2], [-e, -l, -rr, e2]]
                    e = e2
    for r, a in enumerate(rows):
        w = want(a)
        cl.append([P[1, r]] if w == 1 else [-P[1, r]])
        cl.append([Q[1, r]] if w == 0 else [-Q[1, r]])
    if "--cnf" in sys.argv:
        # write the DIMACS instance with its sha256 and stop (the proof is produced and checked elsewhere)
        import hashlib
        path = sys.argv[sys.argv.index("--cnf") + 1]
        with open(path, "w") as fh:
            fh.write("p cnf %d %d\n" % (top[0], len(cl)))
            for c in cl: fh.write(" ".join(map(str, c)) + " 0\n")
        print(json.dumps(dict(func=func, n=n, D=D, mode=mode, order=("--order" in sys.argv), cnf=path, vars=top[0], clauses=len(cl),
                              sha256=hashlib.sha256(open(path, "rb").read()).hexdigest())))
        return
    t0 = time.time()
    with Solver(name="cadical153", bootstrap_with=cl) as S:
        res = S.solve(); model = set(l for l in S.get_model() if l > 0) if res else None
    rec = dict(func=func, n=n, D=D, mode=mode, order=("--order" in sys.argv), rows=len(rows), vars=top[0], clauses=len(cl), sec=round(time.time() - t0, 1),
               result="SAT" if res else "UNSAT")
    if res:
        names = [("x%d" % (j // 2 + 1) if j % 2 == 0 else "~x%d" % (j // 2 + 1)) for j in range(2 * n)] + ["0", "1"]
        def build(v):
            if v > NI: return ("l", [j for j in range(nlit) if sel[v, j] in model][0])
            return ("&" if typ[v] in model else "|", build(2 * v), build(2 * v + 1))
        def ev(t, a):       # Kleene value as (p, q)
            if t[0] == "l": return litpq(t[1], a)
            (p1, q1), (p2, q2) = ev(t[1], a), ev(t[2], a)
            return (p1 & p2, q1 | q2) if t[0] == "&" else (p1 | p2, q1 & q2)
        def show(t): return names[t[1]] if t[0] == "l" else "(%s %s %s)" % (show(t[1]), t[0], show(t[2]))
        T = build(1)
        allrows = list(itertools.product((0, 1, 2), repeat=n))
        chk = lambda a: ev(T, a) == {1: (1, 0), 0: (0, 1), 2: (0, 0)}[want(a)]
        rec["formula"] = show(T)
        rec["boolean_ok"] = all(chk(a) for a in allrows if 2 not in a)
        rec["hazard_free"] = all(chk(a) for a in allrows)
        assert rec["boolean_ok"] and (mode == "plain" or rec["hazard_free"])
    open(out, "a").write(json.dumps(rec) + "\n")
    print(json.dumps({k: rec[k] for k in rec if k != "formula"}))
main()
