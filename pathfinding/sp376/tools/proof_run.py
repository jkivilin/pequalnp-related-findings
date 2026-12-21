"""Proof run for the 4-input AND/OR/NOT library: for one table and a total T, write the CNF of every
split (n, T - n) in DIMACS and the DRUP proof CaDiCaL 1.9.5 (through PySAT) gives for its UNSAT answer.
Usage: proof_run.py TABLE T OUTDIR. The encoding is the one of lib4aig.py, copied here so the file is
self-contained. A proof certifies only that the CNF is unsatisfiable.
"""
import argparse
import itertools
import json
import multiprocessing as mp
import os
import sys
import threading
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

NI = 4
ROWS = range(1 << NI)


def encode(table, n, m):
    """CNF: n AND nodes, at most m NOT gates. Returns (pool, clauses, info)."""
    P = IDPool()
    cl = []
    W = NI + n

    def x(i, r):
        return bool(r >> i & 1) if i < NI else P.id(("x", i, r))

    def add(c):
        out = []
        for p in c:
            if p is True:
                return
            if p is False:
                continue
            out.append(p)
        cl.append(out)

    def lit(v, want):
        """Literal that is true iff v == want (v a bool constant or a variable)."""
        if isinstance(v, bool):
            return v == want
        return v if want else -v

    sel = {}
    for g in range(NI, W):
        opts = []
        for b in range(1, g):
            for a in range(b):
                sel[g, a, b] = P.id(("s", g, a, b))
                opts.append(sel[g, a, b])
        cl.append(opts)
        for i in range(len(opts)):
            for j in range(i + 1, len(opts)):
                cl.append([-opts[i], -opts[j]])
    pa = {g: P.id(("pa", g)) for g in range(NI, W)}
    pb = {g: P.id(("pb", g)) for g in range(NI, W)}
    d = {g: P.id(("d", g)) for g in range(NI, W)}          # true: built as an OR gate (negated value)
    npos = {u: P.id(("np", u)) for u in range(W)}
    nneg = {u: P.id(("nn", u)) for u in range(W)}
    cost = {u: P.id(("c", u)) for u in range(W)}
    for (g, a, b), s in sel.items():
        for r in ROWS:
            y, xa, xb = x(g, r), x(a, r), x(b, r)
            # y -> (xa != pa), y -> (xb != pb)
            add([-s, lit(y, False), lit(xa, True), pa[g]])
            add([-s, lit(y, False), lit(xa, False), -pa[g]])
            add([-s, lit(y, False), lit(xb, True), pb[g]])
            add([-s, lit(y, False), lit(xb, False), -pb[g]])
            for al in (False, True):
                for be in (False, True):
                    add([-s, lit(y, True), lit(xa, not al), pa[g] if al else -pa[g],
                         lit(xb, not be), pb[g] if be else -pb[g]])
        for u, p in ((a, pa[g]), (b, pb[g])):
            cl.append([-s, -p, d[g], nneg[u]])
            cl.append([-s, p, -d[g], nneg[u]])
            cl.append([-s, p, d[g], npos[u]])
            cl.append([-s, -p, -d[g], npos[u]])
    out = W - 1
    po = P.id("po")
    for r in ROWS:
        want = bool(table >> r & 1)
        # x(out) xor po == want
        add([lit(x(out, r), want), po])
        add([lit(x(out, r), not want), -po])
    cl.append([po, npos[out]])
    cl.append([-po, nneg[out]])
    for u in range(W):
        if u < NI:
            cl.append([-nneg[u], cost[u]])
        else:
            cl.append([-nneg[u], d[u], cost[u]])
            cl.append([-npos[u], -d[u], cost[u]])
    for g in range(NI, out):                                # every node feeds a later one
        cl.append([s for (h, a, b), s in sel.items() if g in (a, b)])
    for g in range(NI, out):                                # colex order unless g+1 reads g
        for (h, a, b), s in sel.items():
            if h != g:
                continue
            for (h2, a2, b2), s2 in sel.items():
                if h2 == g + 1 and g not in (a2, b2) and (b2, a2) < (b, a):
                    cl.append([-s, -s2])
    costs = list(cost.values())
    if m < len(costs):
        if m == 0:
            cl.extend([[-c] for c in costs])
        else:
            cl.extend(CardEnc.atmost(costs, m, vpool=P, encoding=EncType.seqcounter).clauses)
    return P, cl, (sel, pa, pb, d, po)


def decode(model, n, info):
    """Gate list [[op, [ins]]] over wires 0..3 then gates, from a model. Gates: and, or, not."""
    sel, pa, pb, d, po = info
    pos = {v for v in model if v > 0}
    gates = []
    wire = {(i, True): i for i in range(NI)}

    def get(u, polarity):
        if (u, polarity) not in wire:
            gates.append(["not", [wire[u, not polarity]]])
            wire[u, polarity] = NI + len(gates) - 1
        return wire[u, polarity]

    for g in range(NI, NI + n):
        (a, b), = [(a, b) for (h, a, b), s in sel.items() if h == g and s in pos]
        ca, cb, isor = pa[g] in pos, pb[g] in pos, d[g] in pos
        # positive value = (a ^ ca) & (b ^ cb); as OR gate: negated value = (a ^ !ca) | (b ^ !cb)
        ia = get(a, (not ca) != isor)
        ib = get(b, (not cb) != isor)
        gates.append(["or" if isor else "and", [ia, ib]])
        wire[g, not isor] = NI + len(gates) - 1
    o = get(NI + n - 1, po not in pos)
    if o != NI + len(gates) - 1:
        raise AssertionError("output is not the last gate")
    return gates


def evaluate(gates):
    vals = [sum(1 << r for r in ROWS if r >> i & 1) for i in range(NI)]
    full = (1 << (1 << NI)) - 1
    for op, ins in gates:
        if op == "not":
            vals.append(full ^ vals[ins[0]])
        elif op == "and":
            vals.append(vals[ins[0]] & vals[ins[1]])
        else:
            vals.append(vals[ins[0]] | vals[ins[1]])
    return vals[-1]


def sha(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def main():
    table, T, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    os.makedirs(out, exist_ok=True)
    for n in range(1, T + 1):
        m = T - n
        P, cl, info = encode(table, n, m)
        base = os.path.join(out, f"{table}_n{n}_m{m}")
        nv = max(abs(l) for c in cl for l in c)
        with open(base + ".cnf", "w") as f:
            f.write(f"p cnf {nv} {len(cl)}\n")
            for c in cl:
                f.write(" ".join(map(str, c)) + " 0\n")
        t0 = time.time()
        with Solver(name="cadical195", bootstrap_with=cl, with_proof=True) as s:
            r = s.solve()
            dt = time.time() - t0
            rec = {"table": table, "n": n, "m": m, "result": {True: "SAT", False: "UNSAT"}[r],
                   "seconds": round(dt, 1), "vars": nv, "clauses": len(cl), "cnf_sha256": sha(base + ".cnf")}
            if r is False:
                proof = s.get_proof()
                with open(base + ".drup", "w") as f:
                    for line in proof:
                        f.write(line + "\n")
                rec.update(proof_lines=len(proof), proof_bytes=os.path.getsize(base + ".drup"),
                           proof_sha256=sha(base + ".drup"))
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    main()
