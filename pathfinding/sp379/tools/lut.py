"""Exact synthesis of circuits whose gates are arbitrary functions of bounded fan-in (SAT, PySAT).

Model: inputs 0..N-1; gate g reads `l` earlier wires (strictly increasing) and applies any function
of them; every gate counts 1; the last gate is the output. With q given, gates are "narrow" (any
function of their first two selected wires, the other slots are ignored and unconstrained) except
at most q "wide" gates of fan-in l: the mixed model "full binary basis plus q oracle gates".
Rows may be a subset of the 2^N inputs (counterexample-guided use): UNSAT on a subset is UNSAT.

As a module: synth(table, N, l, q, cap, ...) -> dict with proven lower bound, and size + gates if found.
As a script: lut.py N TABLE_HEX L [--q Q] [--cap SECONDS] [--max K]
Each SAT call runs in a child process that is killed at the cap. Self-contained.
"""
import argparse
import itertools
import json
import multiprocessing as mp
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def var_masks(N):
    """Truth tables of the N inputs as integers over 2^N rows."""
    R = 1 << N
    return [sum(1 << r for r in range(R) if r >> i & 1) for i in range(N)]


def depends(table, N):
    R = 1 << N
    return [i for i in range(N) if any((table >> r & 1) != (table >> (r ^ (1 << i)) & 1) for r in range(R))]


def encode(table, N, k, l, q, rows):
    P = IDPool()
    cl = []
    W = N + k

    def x(a, r):
        return bool(r >> a & 1) if a < N else P.id(("x", a, r))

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
        if isinstance(v, bool):
            return v == want
        return v if want else -v

    wide = {g: (P.id(("t", g)) if q is not None else None) for g in range(N, W)}
    for g in range(N, W):
        for j in range(l):
            opts = [P.id(("s", g, j, a)) for a in range(g)]
            cl.append(opts)
            for a in range(g):
                for b in range(a + 1, g):
                    cl.append([-opts[a], -opts[b]])
        for j in range(l - 1):                      # strictly increasing slots (only slots 0,1 for narrow gates)
            for a in range(g):
                for b in range(a + 1):
                    c = [-P.id(("s", g, j, a)), -P.id(("s", g, j + 1, b))]
                    if q is not None and j >= 1:
                        c.append(-wide[g])
                    cl.append(c)
        for r in rows:
            v = []
            for j in range(l):
                vj = P.id(("v", g, j, r))
                v.append(vj)
                for a in range(g):
                    s = P.id(("s", g, j, a))
                    xa = x(a, r)
                    add([-s, -vj, lit(xa, True)])
                    add([-s, vj, lit(xa, False)])
            y = x(g, r)
            for pat in range(1 << l):
                pre = [(-v[j] if pat >> j & 1 else v[j]) for j in range(l)]
                f = P.id(("f", g, pat))
                cl.append(pre + [-f, y])
                cl.append(pre + [f, -y])
        if q is not None:                            # narrow gate: the function ignores slots 2..l-1
            for pat in range(1 << l):
                if pat >> 2:
                    f, f0 = P.id(("f", g, pat)), P.id(("f", g, pat & 3))
                    cl.append([wide[g], -f, f0])
                    cl.append([wide[g], f, -f0])
    out = W - 1
    for r in rows:
        add([lit(x(out, r), bool(table >> r & 1))])
    for g in range(N, out):                          # every gate is read by a later gate
        cl.append([P.id(("s", h, j, g)) for h in range(g + 1, W) for j in range(l)])
    if q is not None:
        ws = [wide[g] for g in range(N, W)]
        if q == 0:
            cl.extend([[-w] for w in ws])
        elif q < len(ws):
            cl.extend(CardEnc.atmost(ws, q, vpool=P, encoding=EncType.seqcounter).clauses)
    return P, cl


def decode(P, model, N, k, l, q):
    pos = {v for v in model if v > 0}
    gates = []
    for g in range(N, N + k):
        wires = [next(a for a in range(g) if P.id(("s", g, j, a)) in pos) for j in range(l)]
        lutv = sum(1 << pat for pat in range(1 << l) if P.id(("f", g, pat)) in pos)
        is_wide = q is None or P.id(("t", g)) in pos
        if not is_wide:
            wires, lutv = wires[:2], sum(1 << p for p in range(4) if lutv >> p & 1)
        gates.append([wires, lutv])
    return gates


def evaluate(gates, N):
    R = 1 << N
    full = (1 << R) - 1
    vals = var_masks(N)
    for wires, lutv in gates:
        acc = 0
        for pat in range(1 << len(wires)):
            if lutv >> pat & 1:
                m = full
                for j, a in enumerate(wires):
                    m &= vals[a] if pat >> j & 1 else full ^ vals[a]
                acc |= m
        vals.append(acc)
    return vals[-1]


def _child(conn, table, N, k, l, q, rows, solver):
    P, cl = encode(table, N, k, l, q, rows)
    with Solver(name=solver, bootstrap_with=cl) as s:
        r = s.solve()
        conn.send((r, decode(P, s.get_model(), N, k, l, q) if r else None))


def call(table, N, k, l, q, rows, cap, solver="cadical195"):
    """One SAT call in a child process. Returns ('SAT', gates) | ('UNSAT', None) | ('CAP', None), seconds."""
    a, b = mp.Pipe(duplex=False)
    p = mp.get_context("fork").Process(target=_child, args=(b, table, N, k, l, q, rows, solver))
    t0 = time.time()
    p.start()
    if a.poll(cap):
        r, gates = a.recv()
        p.join()
        return ("SAT" if r else "UNSAT"), gates, time.time() - t0
    p.kill()
    p.join()
    return "CAP", None, time.time() - t0


def solve_k(table, N, k, l, q, cap, cegar, solver="cadical195"):
    """Exactly k gates. With cegar, rows are added on demand (sound: UNSAT on a subset is UNSAT)."""
    R = 1 << N
    t0 = time.time()
    if not cegar:
        res, gates, _ = call(table, N, k, l, q, range(R), cap, solver)
        return res, gates, time.time() - t0, R
    import random
    rng = random.Random(1)
    rows = sorted(rng.sample(range(R), min(R, 64)))
    while True:
        left = cap - (time.time() - t0)
        if left <= 0:
            return "CAP", None, time.time() - t0, len(rows)
        res, gates, _ = call(table, N, k, l, q, rows, left, solver)
        if res != "SAT":
            return res, None, time.time() - t0, len(rows)
        diff = evaluate(gates, N) ^ table
        if diff == 0:
            return "SAT", gates, time.time() - t0, len(rows)
        bad = [r for r in range(R) if diff >> r & 1]
        rows = sorted(set(rows) | set(rng.sample(bad, min(len(bad), 32))))


def synth(table, N, l, q=None, cap=600.0, kmax=12, cegar=False, solver="cadical195"):
    """Smallest k: tries k upward from a dependency bound. Returns a dict (lower is proven; size if found)."""
    R = 1 << N
    full = (1 << R) - 1
    dep = depends(table, N)
    rec = {"N": N, "l": l, "q": q, "lower": 0, "size": None, "gates": None, "log": []}
    if table in (0, full) or table in var_masks(N):
        rec.update(size=0, gates=[])
        return rec
    width = 2 if q == 0 else l
    k = max(1, -(-(len(dep) - 1) // (width - 1))) if q in (None, 0) else 1
    if q not in (None, 0):                            # q wide gates save at most q (l - 2) inputs
        k = max(1, len(dep) - 1 - q * (l - 2))
    rec["lower"] = k
    while k <= kmax:
        res, gates, dt, nrows = solve_k(table, N, k, l, q, cap, cegar, solver)
        rec["log"].append([k, res, round(dt, 1), nrows])
        if res == "SAT":
            assert evaluate(gates, N) == table and len(gates) == k
            rec.update(size=k, gates=gates)
            return rec
        if res == "CAP":
            return rec
        rec["lower"] = k + 1
        k += 1
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("N", type=int)
    ap.add_argument("table")
    ap.add_argument("l", type=int)
    ap.add_argument("--q", type=int)
    ap.add_argument("--cap", type=float, default=600)
    ap.add_argument("--max", type=int, default=12)
    ap.add_argument("--cegar", action="store_true")
    o = ap.parse_args()
    rec = synth(int(o.table, 16), o.N, o.l, o.q, o.cap, o.max, o.cegar)
    print(json.dumps(rec))
    return 0


if __name__ == "__main__":
    sys.exit(main())
