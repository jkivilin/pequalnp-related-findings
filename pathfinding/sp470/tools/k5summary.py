#!/usr/bin/env python3
"""SP470 S3 on K5: summary table of out/k5/results.jsonl (one line per function, mode, depth)."""
import json, sys, os
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "out", "k5", "results.jsonl")
recs = [json.loads(l) for l in open(path) if l.strip()]
tot_solve = sum(r.get("solve_sec", 0) for r in recs); tot_chk = sum(r.get("drat_sec", 0) for r in recs); tot_gen = sum(r.get("gen_sec", 0) for r in recs)
for r in recs:
    s = "%-14s %-7s %-4s d%d  %-8s solve %7.1fs" % (r["name"], r["func"], r["mode"], r["depth"], r["result"], r.get("solve_sec", 0))
    if r["result"] == "UNSAT": s += "  drat %s %.1fs  cnf %s" % (r.get("drat"), r.get("drat_sec", 0), r["cnf_sha256"][:16])
    if r["result"] == "SAT":
        s += "  eval_ok %s neg %s leaves %s depth %s" % (r.get("eval_ok"), r.get("has_negation"), r.get("formula_leaves"), r.get("formula_depth"))
        if r.get("cnf_sha256"): s += "  cnf %s" % r["cnf_sha256"][:16]
    print(s)
    if r["result"] == "SAT": print("      ", r["formula"])
print("total: gen %.0fs, solve %.0fs, drat %.0fs, sum %.2f h" % (tot_gen, tot_solve, tot_chk, (tot_gen + tot_solve + tot_chk) / 3600))
