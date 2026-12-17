"""Merge b2exact results (out/ main runs from size 1 upward, out_ub/ single-size runs, out_sym/ single-size
runs with --first01, out_k/, out_p/ portfolio runs, out_v/ re-checks) into one table.
exact = a circuit of size S was found and every size 1..S-1 was refuted by some run."""
import glob
import json
import os
import re

here = os.path.dirname(os.path.abspath(__file__))
jobs = [l.split() for l in open(os.path.join(here, "jobs.txt")) if l.strip()]
rows = []
for name, n, table in jobs:
    sat, unsat, trivial = [], set(), None
    for f in [os.path.join(here, "out", name + ".json")] + glob.glob(os.path.join(here, "out_ub", name + "_s*.json")) + glob.glob(os.path.join(here, "out_sym", name + "_s*.json")) + glob.glob(os.path.join(here, "out_k", name + "_s*.json")) + glob.glob(os.path.join(here, "out_p", name + "_s*.json")) + glob.glob(os.path.join(here, "out_v", name + "_*.json")):
        if os.path.exists(f):
            d = json.load(open(f))
            if d.get("trivial"):
                trivial = d["size"]
            if d.get("size") is not None:
                sat.append(d["size"])
            unsat.update(d.get("unsat_sizes", []))
    for f in [os.path.join(here, "out", name + ".log")] + glob.glob(os.path.join(here, "out_ub", name + "_s*.log")) + glob.glob(os.path.join(here, "out_sym", name + "_s*.log")) + glob.glob(os.path.join(here, "out_k", name + "_s*.log")) + glob.glob(os.path.join(here, "out_p", name + "_s*.log")) + glob.glob(os.path.join(here, "out_v", name + "_*.log")):
        if os.path.exists(f):
            text = open(f).read()
            for m in re.finditer(r"UNSAT n=\d+ s=(\d+)", text):
                unsat.add(int(m.group(1)))
            for line in text.splitlines():
                if line.startswith("{"):
                    d = json.loads(line)
                    if d.get("trivial"):
                        trivial = d["size"]
                        sat.append(d["size"])
    best = min(sat) if sat else None
    lo = 1
    while lo in unsat:
        lo += 1
    if trivial is not None:
        status = "exact (trivial)"
    elif best is not None and lo >= best:
        status = "exact"
    elif best is not None:
        status = "bracket"
    else:
        status = "lower bound only"
    rows.append((name, int(n), table, lo, best, status))

def label(n, status):
    # n <= 3: brute.c covers sizes <= 4; n = 4: every smaller size refuted by CaDiCaL and Glucose (no rule (d)).
    if status.startswith("exact (trivial)"):
        return "E-brute"
    if status == "exact":
        return {2: "E-brute", 3: "E-brute", 4: "E-SAT, 2 solvers"}.get(n, "E-SAT")
    if status == "bracket":
        return "LB E-SAT, UB circuit"
    return "LB E-SAT"


print("| function | n | table | lower bound | upper bound | status | label |")
print("|---|---|---|---|---|---|---|")
for name, n, table, lo, best, status in rows:
    print("| %s | %d | %s | %s | %s | %s | %s |" % (name, n, table, lo if best is None or lo < best else best,
                                                     best if best is not None else "-", status, label(n, status)))
