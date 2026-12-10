# SPDX-License-Identifier: Apache-2.0
"""Circuit search with binary and ternary monotone nodes; cost = binary gates after expansion.

Usage: monosat3.py [--solver NAME] GRAPH SECONDS THREADS OUTDIR COST NODES...
NAME is cryptominisat (default, uses THREADS) or a python-sat solver such as cadical195 or
kissat404 (one thread).
NODES == COST allows only binary gates (control); fewer nodes forces ternary ones.
A miss for NODES < COST does not rule out a circuit of that cost.
"""
import sys, os, json, time, itertools
import threading
from pycryptosat import Solver as CmsSolver
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import graph as graphs

BIN = ("and2", "or2")
TER = ("and3", "or3", "andor", "orand")   # andor: x&(y|z), orand: x|(y&z)
SYM = ("and2", "or2", "and3", "or3")

class PysatSolver:
    """pycryptosat's add_clause / solve() -> (sat, model) on a python-sat solver; None on timeout."""

    def __init__(self, name, time_limit):
        from pysat.solvers import Solver
        self.s, self.limit, self.name = Solver(name=name), time_limit, name

    def add_clause(self, c):
        self.s.add_clause(c)

    def solve(self):
        if any(k in self.name for k in ("kissat", "cadical", "lingeling")):
            print(f"note: python-sat cannot interrupt {self.name}; running without the time limit",
                  file=sys.stderr, flush=True)
            sat = self.s.solve()
        else:
            timer = threading.Timer(self.limit, self.s.interrupt)
            timer.start()
            sat = self.s.solve_limited(expect_interrupt=True)
            timer.cancel()
        model = self.s.get_model() if sat else None
        return sat, (None if model is None else [None] + [v > 0 for v in model])


SOLVER = "cryptominisat"


def solve(graph, cost, nodes, limit, threads):
    N, f = graph.n, graph.f
    rows = graph.critical_rows()
    R = range(len(rows))
    s = CmsSolver(threads=threads, time_limit=limit) if SOLVER == "cryptominisat" else PysatSolver(SOLVER, limit)
    cnt = [0]
    def new():
        cnt[0] += 1
        return cnt[0]
    def at_most_one(lits):
        prev = None
        for v in lits:
            c = new()
            s.add_clause([-v, c])
            if prev is not None:
                s.add_clause([-prev, c]); s.add_clause([-prev, -v])
            prev = c
    T = new(); s.add_clause([T])
    val = [[T if r >> i & 1 else -T for r in rows] for i in range(N)]
    allowed = BIN + (TER if nodes < cost else ())
    unused = graph.unused_inputs()
    G = []
    for g in range(nodes):
        n = N + g
        op = {o: new() for o in allowed}
        ter = new()
        s.add_clause(list(op.values())); at_most_one(list(op.values()))
        for o, v in op.items():
            s.add_clause([-v, ter if o in TER else -ter])
        sel = [[new() for _ in range(n)] for _ in range(3)]
        x, y, z = sel
        for k in range(3):
            at_most_one(sel[k])
            for a in unused:
                s.add_clause([-sel[k][a]])
        s.add_clause(x); s.add_clause(y); s.add_clause([-ter] + z)
        for v in z:
            s.add_clause([ter, -v])
        for a in range(n):
            for b in range(n):
                if b <= a:
                    s.add_clause([-y[a], -z[b]])              # y < z
                    for o in SYM:
                        if o in op: s.add_clause([-op[o], -x[a], -y[b]])   # x < y
            s.add_clause([-x[a], -y[a]]); s.add_clause([-x[a], -z[a]])
        ops_in = [[new() for _ in R] for _ in range(3)]
        for k in range(3):
            for a in range(n):
                for t in R:
                    s.add_clause([-sel[k][a], -ops_in[k][t], val[a][t]])
                    s.add_clause([-sel[k][a], ops_in[k][t], -val[a][t]])
        out = [new() for _ in R]
        for t in R:
            X, Y, Z, o = ops_in[0][t], ops_in[1][t], ops_in[2][t], out[t]
            table = {
                "and2":  ([-o, X], [-o, Y], [o, -X, -Y]),
                "or2":   ([o, -X], [o, -Y], [-o, X, Y]),
                "and3":  ([-o, X], [-o, Y], [-o, Z], [o, -X, -Y, -Z]),
                "or3":   ([o, -X], [o, -Y], [o, -Z], [-o, X, Y, Z]),
                "andor": ([-o, X], [-o, Y, Z], [o, -X, -Y], [o, -X, -Z]),
                "orand": ([o, -X], [o, -Y, -Z], [-o, X, Y], [-o, X, Z]),
            }
            for name, v in op.items():
                for c in table[name]:
                    s.add_clause([-v] + c)
        # top[a]: the largest operand wire is at least a
        top = [new() for _ in range(n)]
        for a in range(n):
            here = [x[a], y[a], z[a]]
            for v in here:
                s.add_clause([-v, top[a]])
            if a + 1 < n:
                s.add_clause([-top[a + 1], top[a]])
                s.add_clause([-top[a], top[a + 1]] + here)
            else:
                s.add_clause([-top[a]] + here)
        val.append(out)
        G.append((op, ter, sel, top))
    # independent adjacent nodes are ordered by largest operand (output node excluded)
    for g in range(nodes - 2):
        h = G[g + 1]
        reads = [h[2][k][N + g] for k in range(3)]
        for a in range(N + g):
            s.add_clause(reads + [-G[g][3][a], h[3][a]])
    # total cost: at most cost - nodes ternary nodes (sequential counter)
    lim = cost - nodes
    if lim < nodes:
        prev = []
        for g in range(nodes):
            t = G[g][1]
            if lim == 0:
                s.add_clause([-t]); continue
            cur = [new() for _ in range(lim)]
            s.add_clause([-t, cur[0]])
            if prev:
                for j in range(lim):
                    s.add_clause([-prev[j], cur[j]])
                for j in range(1, lim):
                    s.add_clause([-t, -prev[j - 1], cur[j]])
                s.add_clause([-t, -prev[lim - 1]])
            prev = cur
    for t, r in enumerate(rows):
        s.add_clause([val[-1][t] if f(r) else -val[-1][t]])
    t0 = time.time()
    sat, model = s.solve()
    secs = time.time() - t0
    print(f"cost={cost} nodes={nodes} vars={cnt[0]} result={sat} secs={secs:.1f}", flush=True)
    if not sat:
        return sat, None
    found = []
    for op, ter, sel, _ in G:
        name, = [o for o, v in op.items() if model[v]]
        args = [a for k in range(3 if name in TER else 2) for a, v in enumerate(sel[k]) if model[v]]
        found.append((name, args))
    return True, found

def expand(N, found):
    """Binary gate list with wires renumbered; the last gate is the output."""
    gates, wire = [], list(range(N))
    def emit(op, a, b):
        gates.append((op, (a, b)))
        return N + len(gates) - 1
    for name, args in found:
        w = [wire[a] for a in args]
        if name == "and2": out = emit("and", *w)
        elif name == "or2": out = emit("or", *w)
        elif name == "and3": out = emit("and", emit("and", w[0], w[1]), w[2])
        elif name == "or3": out = emit("or", emit("or", w[0], w[1]), w[2])
        elif name == "andor": t = emit("or", w[1], w[2]); out = emit("and", w[0], t)
        else: t = emit("and", w[1], w[2]); out = emit("or", w[0], t)
        wire.append(out)
    return gates

if __name__ == "__main__":
    if sys.argv[1] == "--solver":
        SOLVER = sys.argv[2]
        del sys.argv[1:3]
    graph = graphs.load(sys.argv[1])
    limit, threads, outdir, cost = float(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
    os.makedirs(outdir, exist_ok=True)
    for nodes in [int(v) for v in sys.argv[6:]]:
        sat, found = solve(graph, cost, nodes, limit, threads)
        if sat:
            gates = expand(graph.n, found)
            assert len(gates) <= cost and graph.check(gates), "expanded circuit is wrong or too large"
            print(f"verified on all inputs, {len(gates)} gates: {gates}", flush=True)
            json.dump(gates, open(f"{outdir}/witness{len(gates)}_n{nodes}.json", "w"))
