# SPDX-License-Identifier: Apache-2.0
"""Binary-gate search: is there a fan-in-two AND/OR circuit with K gates for a monotone target?

Usage: monosat.py TARGET SECONDS THREADS OUTDIR K...   (stops at the first K without a circuit)
"""
import sys, os, json, time, itertools
from pycryptosat import Solver
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import graph as graphs

def solve(graph, k, limit, threads):
    N, f = graph.n, graph.f
    rows = graph.critical_rows()
    s = Solver(threads=threads, time_limit=limit)
    cnt = [0]
    def new():
        cnt[0] += 1
        return cnt[0]
    T = new(); s.add_clause([T])
    val = [[T if r >> i & 1 else -T for r in rows] for i in range(N)]
    sels, ops = [], []
    unused = set(graph.unused_inputs())
    for g in range(k):
        pairs = list(itertools.combinations([w for w in range(N + g) if w not in unused], 2))
        pairs.sort(key=lambda p: (p[1], p[0]))
        sel = {p: new() for p in pairs}
        o = new()
        out = [new() for _ in rows]
        left, right = [new() for _ in rows], [new() for _ in rows]
        s.add_clause(list(sel.values()))
        # sequential-counter at-most-one
        prev = None
        for v in sel.values():
            c = new()
            s.add_clause([-v, c])
            if prev is not None:
                s.add_clause([-prev, c]); s.add_clause([-prev, -v])
            prev = c
        for (a, b), v in sel.items():
            for t in range(len(rows)):
                for wire, operand in ((a, left[t]), (b, right[t])):
                    s.add_clause([-v, -operand, val[wire][t]])
                    s.add_clause([-v, operand, -val[wire][t]])
        for t in range(len(rows)):
            l, r, y = left[t], right[t], out[t]
            for c in ([-y, l, r], [-y, l, o], [-y, r, o], [y, -l, -r], [y, -l, -o], [y, -r, -o]):
                s.add_clause(c)
        val.append(out); sels.append(sel); ops.append(o)
    # no two gates with the same operands and operation
    for g in range(k):
        for h in range(g + 1, k):
            for p, v in sels[g].items():
                w = sels[h][p]
                s.add_clause([-v, -w, ops[g], ops[h]]); s.add_clause([-v, -w, -ops[g], -ops[h]])
    # a gate that does not read its predecessor can be ordered by operand pair (output gate excluded)
    for g in range(k - 2):
        h = g + 1
        for p, v in sels[g].items():
            for q, w in sels[h].items():
                if N + g not in q and (q[1], q[0]) < (p[1], p[0]):
                    s.add_clause([-v, -w])
    for t, r in enumerate(rows):
        s.add_clause([val[-1][t] if f(r) else -val[-1][t]])
    t0 = time.time()
    sat, model = s.solve()
    print(f"k={k} rows={len(rows)} vars={cnt[0]} result={sat} secs={time.time()-t0:.1f}", flush=True)
    if not sat:
        return sat, None
    gates = []
    for g in range(k):
        (a, b), = [p for p, v in sels[g].items() if model[v]]
        gates.append(("or" if model[ops[g]] else "and", (a, b)))
    return True, gates

if __name__ == "__main__":
    graph = graphs.load(sys.argv[1])
    limit, threads, out = float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    os.makedirs(out, exist_ok=True)
    for k in [int(v) for v in sys.argv[5:]]:
        sat, gates = solve(graph, k, limit, threads)
        if not sat:
            print("unsat" if sat is False else "timeout"); break
        assert graph.check(gates), "model fails on the full truth table"
        print("verified on all inputs:", gates, flush=True)
        json.dump(gates, open(f"{out}/witness{k}.json", "w"))
