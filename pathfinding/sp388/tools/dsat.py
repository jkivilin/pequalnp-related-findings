"""Exact gate count of depth-<=D circuits for 4-input functions, by SAT, one NPN representative each.

Model: unbounded fan-in AND and OR gates; inputs are the 8 literals (free); size = number of gates;
depth = number of gates on a longest path. A circuit is a list of s gates, gate g reading any literals
and any earlier gates; fan-out is unrestricted. Depth is enforced by lower-bound counters:
ge[g][l] means "gate g has depth at least l"; reading gate h forces depth(g) >= depth(h) + 1, and no
gate may reach depth D + 1.
A gate may read nothing (then it is a constant) or one wire; such gates are allowed but never save a
gate. The 221 classes are the 222 NPN classes minus the class of the two constants.
For a table and D the sizes s = 1, 2, ... are tried; the first satisfiable s is exact. Every found
circuit is re-evaluated, and its real depth and gate count are checked.
Usage: dsat.py OUT.jsonl DEPTHS(comma) [PROCS] [--only T,T,...]
Output lines: {"rep", "D", "size", "gates": [[type, [inputs]], ...], "seconds"}; input w < 8 is literal
w (2i = x_i, 2i + 1 = NOT x_i), w >= 8 is gate w - 8. Self-contained (needs PySAT).
"""
import itertools
import json
import multiprocessing as mp
import sys
import time

from pysat.formula import IDPool
from pysat.solvers import Solver

FULL = 0xFFFF
ROWS = range(16)
LIT = []
for i in range(4):
    p = sum(1 << r for r in ROWS if r >> i & 1)
    LIT += [p, FULL ^ p]
PERMS = list(itertools.permutations(range(4)))


def permute(t, p):
    out = 0
    for r in ROWS:
        if t >> r & 1:
            out |= 1 << sum(((r >> i) & 1) << p[i] for i in range(4))
    return out


def negin(t, i):
    out = 0
    for r in ROWS:
        if t >> r & 1:
            out |= 1 << (r ^ (1 << i))
    return out


def npn_classes():
    seen, reps = set(), []
    for t in range(1, FULL):
        if t in seen:
            continue
        orbit = set()
        for mask in range(16):
            u = t
            for i in range(4):
                if mask >> i & 1:
                    u = negin(u, i)
            for v in (u, FULL ^ u):
                for p in PERMS:
                    orbit.add(permute(v, p))
        seen |= orbit
        reps.append(min(orbit))
    return reps


def encode(table, s, D):
    P = IDPool()
    cl = []
    t = lambda g: P.id(("t", g))
    sel = lambda g, w: P.id(("s", g, w))
    val = lambda g, r: P.id(("v", g, r))
    ge = lambda g, l: P.id(("d", g, l))
    for g in range(s):
        for l in range(2, D):
            cl.append([-ge(g, l + 1), ge(g, l)])
        for h in range(g):
            w = 8 + h
            if D == 1:
                cl.append([-sel(g, w)])
                continue
            cl.append([-sel(g, w), ge(g, 2)])
            for l in range(2, D):
                cl.append([-sel(g, w), -ge(h, l), ge(g, l + 1)])
            if D >= 2:
                cl.append([-sel(g, w), -ge(h, D)])
        for r in ROWS:
            big_and = [-t(g), val(g, r)]
            big_or = [t(g), -val(g, r)]
            for w in range(8):
                lv = bool(LIT[w] >> r & 1)
                if not lv:
                    cl.append([-t(g), -sel(g, w), -val(g, r)])
                    big_and.append(sel(g, w))
                else:
                    cl.append([t(g), -sel(g, w), val(g, r)])
                    big_or.append(sel(g, w))
            for h in range(g):
                w = 8 + h
                cl.append([-t(g), -sel(g, w), -val(g, r), val(h, r)])
                cl.append([t(g), -sel(g, w), -val(h, r), val(g, r)])
                b = P.id(("b", g, h, r))
                cl.append([-b, sel(g, w)])
                cl.append([-b, -val(h, r)])
                big_and.append(b)
                c = P.id(("c", g, h, r))
                cl.append([-c, sel(g, w)])
                cl.append([-c, val(h, r)])
                big_or.append(c)
            cl.append(big_and)
            cl.append(big_or)
    for r in ROWS:
        cl.append([val(s - 1, r) if table >> r & 1 else -val(s - 1, r)])
    return P, cl


def decode(P, model, s):
    pos = set(v for v in model if v > 0)
    gates = []
    for g in range(s):
        typ = "and" if P.id(("t", g)) in pos else "or"
        ins = [w for w in range(8 + g) if P.id(("s", g, w)) in pos]
        gates.append([typ, ins])
    return gates


def evaluate(gates):
    vals, depth = list(LIT), [0] * 8
    for typ, ins in gates:
        v = FULL if typ == "and" else 0
        for w in ins:
            v = (v & vals[w]) if typ == "and" else (v | vals[w])
        vals.append(v)
        depth.append(1 + max((depth[w] for w in ins), default=0))
    return vals[-1], depth[-1]


def one(job):
    table, D = job
    t0 = time.time()
    if table in LIT:
        return {"rep": table, "D": D, "size": 0, "gates": [], "seconds": 0.0}
    s = 1
    while True:
        P, cl = encode(table, s, D)
        with Solver(name="cadical195", bootstrap_with=cl) as S:
            if S.solve():
                gates = decode(P, S.get_model(), s)
                v, d = evaluate(gates)
                if v != table or d > D or len(gates) != s:
                    raise AssertionError((table, D, s, v, d))
                return {"rep": table, "D": D, "size": s, "gates": gates, "seconds": round(time.time() - t0, 1)}
        s += 1


def main():
    out, depths = sys.argv[1], [int(x) for x in sys.argv[2].split(",")]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].startswith("--") else 8
    reps = npn_classes()
    if "--only" in sys.argv:
        reps = [int(x) for x in sys.argv[sys.argv.index("--only") + 1].split(",")]
    jobs = [(t, D) for D in depths for t in reps]
    with mp.Pool(procs) as pool, open(out, "w") as f:
        for rec in pool.imap_unordered(one, jobs, chunksize=1):
            f.write(json.dumps(rec) + "\n")
            f.flush()
    print("classes", len(reps), "jobs", len(jobs))


if __name__ == "__main__":
    main()
