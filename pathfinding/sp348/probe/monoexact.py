"""Exact monotone circuit size (AND/OR gates of fan-in two, inputs free) by SAT. Own encoding.

Usage: monoexact.py N TABLE_HEX NAME OUTDIR [--max S] [--cap SECONDS]
TABLE_HEX: bit t = f(row t), row t has x_i = bit i of t. For s = 1, 2, ...: is there a circuit of exactly s
gates whose last gate is f? SAT answers are decoded and re-evaluated on every row. UNSAT at all smaller
sizes means the size is exact (a solver UNSAT is a complete search, not a certificate). A size whose run
exceeds the cap is reported as open (later sizes then get at most 60 s), and the result is a bracket.
Symmetry breaking that keeps a smallest circuit: every non-output gate is read by a later gate; adjacent
independent non-output gates are ordered by their input pair.
"""
import json, sys, time, threading
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def encode(n, f, s):
    rows = 1 << n; pool = IDPool(); cl = []
    last = n + s - 1
    val = lambda g, t: pool.id(("v", g, t))
    typ = lambda g: pool.id(("a", g))          # true = AND, false = OR
    sel = lambda g, j, k: pool.id(("s", g, j, k))
    pairs = {g: [(j, k) for j in range(g) for k in range(j + 1, g)] for g in range(n, n + s)}
    for g in range(n, n + s):
        cl.extend(CardEnc.equals(lits=[sel(g, j, k) for (j, k) in pairs[g]], bound=1, vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
        for (j, k) in pairs[g]:
            sv = sel(g, j, k)
            for t in range(rows):
                def lit(w, pos):
                    if w < n:
                        b = (t >> w) & 1
                        return None if b == pos else False      # None: literal true; False: literal false
                    return val(w, t) if pos else -val(w, t)
                # AND: v -> a, v -> b, a & b -> v ; OR: a -> v, b -> v, v -> a | b
                for (a_typ, clauses) in ((typ(g), [[-val(g, t), (j, 1)], [-val(g, t), (k, 1)], [val(g, t), (j, 0), (k, 0)]]),
                                         (-typ(g), [[val(g, t), (j, 0)], [val(g, t), (k, 0)], [-val(g, t), (j, 1), (k, 1)]])):
                    for c in clauses:
                        out = [-sv, -a_typ]; sat = False
                        for x in c:
                            if isinstance(x, tuple):
                                l = lit(x[0], x[1])
                                if l is None: sat = True; break
                                if l is False: continue
                                out.append(l)
                            else:
                                out.append(x)
                        if not sat: cl.append(out)
        if g != last:
            cl.append([sel(h, j, k) for h in range(g + 1, n + s) for (j, k) in pairs[h] if g in (j, k)])
    for g in range(n, last - 1):
        h = g + 1
        for (a, b) in pairs[g]:
            for (c, d) in pairs[h]:
                if g not in (c, d) and (c, d) < (a, b):
                    cl.append([-sel(g, a, b), -sel(h, c, d)])
    for t in range(rows):
        cl.append([val(last, t) if f[t] else -val(last, t)])
    return pool, cl, pairs

def main():
    a = sys.argv[1:]; n = int(a[0]); T = int(a[1], 16); name = a[2]; outdir = a[3]
    smax = int(a[a.index("--max") + 1]) if "--max" in a else 16
    cap = float(a[a.index("--cap") + 1]) if "--cap" in a else 600.0
    rows = 1 << n; f = [(T >> t) & 1 for t in range(rows)]
    res = {"name": name, "n": n, "table": a[1], "refuted": [], "open": [], "size": None, "circuit": None}
    triv = all(v == 0 for v in f) or all(v == 1 for v in f) or any(all(f[t] == (t >> i) & 1 for t in range(rows)) for i in range(n))
    if triv:
        res["size"] = 0
    else:
        for s in range(1, smax + 1):
            pool, cl, pairs = encode(n, f, s)
            with Solver(name="cadical195", bootstrap_with=cl) as S:
                def stop():
                    try: S.interrupt()
                    except Exception: pass
                timer = threading.Timer(cap if not res["open"] else min(cap, 60.0), stop); timer.start()
                r = S.solve_limited(expect_interrupt=True); timer.cancel()
                if r is None:
                    res["open"].append(s); json.dump(res, open(f"{outdir}/{name}.json", "w")); continue
                if not r:
                    res["refuted"].append(s); json.dump(res, open(f"{outdir}/{name}.json", "w")); continue
                m = set(l for l in S.get_model() if l > 0)
                circ = []
                for g in range(n, n + s):
                    (j, k), = [(j, k) for (j, k) in pairs[g] if pool.id(("s", g, j, k)) in m]
                    circ.append((j, k, "and" if pool.id(("a", g)) in m else "or"))
                for t in range(rows):
                    w = [(t >> i) & 1 for i in range(n)]
                    for (j, k, op) in circ:
                        w.append(w[j] & w[k] if op == "and" else w[j] | w[k])
                    assert w[-1] == f[t], "decoded circuit wrong"
                res["size"] = s; res["circuit"] = circ; break
    json.dump(res, open(f"{outdir}/{name}.json", "w"))
    print(name, "size", res["size"], "refuted", res["refuted"], "open", res["open"], flush=True)

main()
