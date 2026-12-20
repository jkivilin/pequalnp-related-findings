"""Exact AND/OR/NOT sizes (fan-in 2, NOT gates counted) with one optimal circuit for every 4-input table.

Method: SAT over AND-inverter graphs. A circuit with N two-input AND nodes with complemented edges
is built from AND gates (positive value) or OR gates (negated value, De Morgan); a wire needed in
its other polarity costs one NOT gate. Size = N + NOT gates. For a table the totals S = 1, 2, ... are
tried; S is exact when every split (N, S - 1 - N) and all smaller ones were refuted (UNSAT) and a
circuit with S gates was found and re-evaluated. One representative per input-permutation class.

Usage: lib4aig.py OUT.jsonl [--procs P] [--cap SECONDS] [--only T,T,...]
OUT.jsonl: one line per class {"rep", "size", "gates", "calls", "seconds", "slowest"}; "size" is null
with "unknown": [S, n, m] when a call hit the cap. Resumes: classes already in OUT.jsonl are skipped.
Single self-contained file (needs PySAT with CaDiCaL 1.9.5).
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


CAP = 7200.0


def call(table, n, m):
    P, cl, info = encode(table, n, m)
    t0 = time.time()
    with Solver(name="maplechrono", bootstrap_with=cl) as s:
        timer = threading.Timer(CAP, s.interrupt)
        timer.start()
        r = s.solve_limited(expect_interrupt=True)
        timer.cancel()
        model = s.get_model() if r else None
    return r, model, info, time.time() - t0


def solve(table):
    t0 = time.time()
    full = (1 << (1 << NI)) - 1
    rec = {"rep": table, "size": None, "gates": None, "calls": 0, "slowest": [], "solver": "maplechrono"}
    for i in range(NI):
        v = sum(1 << r for r in ROWS if r >> i & 1)
        if table == v:
            rec.update(size=0, gates=[])
        elif table == full ^ v:
            rec.update(size=1, gates=[["not", [i]]])
    if table in (0, full):
        rec["constant"] = True
    if rec["size"] is not None or table in (0, full):
        rec["seconds"] = 0.0
        return rec
    dead, log, S = {}, [], 1
    while rec["size"] is None and "unknown" not in rec:
        for n in range(1, S + 1):
            m = S - n
            if dead.get(n, -1) >= m:
                continue
            r, model, info, dt = call(table, n, m)
            log.append([n, m, {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[r], round(dt, 2)])
            if r is None:
                rec["unknown"] = [S, n, m]
                break
            if r:
                gates = decode(model, n, info)
                if evaluate(gates) != table:
                    raise AssertionError(f"decoded circuit computes another table: {table}")
                if len(gates) != S:
                    raise AssertionError(f"decoded circuit has {len(gates)} gates at S = {S}: {table}")
                rec.update(size=S, gates=gates)
                break
            dead[n] = m
        S += 1
    rec.update(calls=len(log), slowest=sorted(log, key=lambda e: -e[3])[:3], seconds=round(time.time() - t0, 1))
    return rec


def permute(t, p):
    out = 0
    for y in ROWS:
        xx = sum((y >> p[i] & 1) << i for i in range(NI))
        out |= (t >> xx & 1) << y
    return out


def representatives():
    perms = list(itertools.permutations(range(NI)))
    reps, seen = [], set()
    for t in range(1 << (1 << NI)):
        if t not in seen:
            seen |= {permute(t, p) for p in perms}
            reps.append(t)
    return reps


def main():
    global CAP
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--procs", type=int, default=8)
    ap.add_argument("--cap", type=float, default=7200)
    ap.add_argument("--only")
    o = ap.parse_args()
    CAP = o.cap
    done = set()
    if os.path.exists(o.out):
        done = {json.loads(l)["rep"] for l in open(o.out) if l.strip()}
    reps = representatives()
    assert len(reps) == 3984
    if o.only:
        reps = [int(t) for t in o.only.split(",")]
    todo = [t for t in reps if t not in done]
    print(f"{len(reps)} classes, {len(todo)} to solve, cap {CAP:.0f} s per call", flush=True)
    t0 = time.time()
    with mp.get_context("fork").Pool(o.procs) as pool, open(o.out, "a") as f:
        for k, rec in enumerate(pool.imap_unordered(solve, todo), 1):
            f.write(json.dumps(rec) + "\n")
            f.flush()
            if k % 100 == 0 or k == len(todo):
                print(f"{k}/{len(todo)} after {time.time() - t0:.0f} s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
