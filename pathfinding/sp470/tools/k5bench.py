#!/usr/bin/env python3
"""SP470: time the PySAT CaDiCaL binding on a stored CNF (out/k5/cnf/NAME.cnf.gz) to compare with the native solver's recorded time.
Usage: k5bench.py NAME [SOLVER]   (default cadical153)"""
import sys, os, time, gzip, json
from pysat.formula import CNF
from pysat.solvers import Solver

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "out", "k5")
name = sys.argv[1]; sname = sys.argv[2] if len(sys.argv) > 2 else "cadical153"
base = [json.loads(l) for l in open(OUT + "/results.jsonl") if json.loads(l)["name"] == name][0]
with gzip.open(OUT + "/cnf/%s.cnf.gz" % name, "rt") as fh:
    f = CNF(from_fp=fh)
t0 = time.time()
with Solver(name=sname, bootstrap_with=f.clauses) as S:
    res = S.solve()
print(json.dumps(dict(name=name, solver=sname, result="SAT" if res else "UNSAT", binding_sec=round(time.time() - t0, 1),
                      native_sec=base["solve_sec"], native_result=base["result"])))
