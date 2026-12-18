"""Builds probe/table.md from probe/out/*.json (results of deletions_exact.py). Self-contained.

Only exact values (every smaller size refuted) are printed as numbers; anything else as [lo, hi]
(lo = least size refuted by neither search, hi = smallest circuit found there or by
the descending search in probe/out_hi, '?' if none)."""
import json, os, sys

base = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "probe")

def minterms(n, tab):
    T = [(tab >> t) & 1 for t in range(1 << n)]
    mins = []
    for t in range(1 << n):
        if T[t] and not any(T[t & ~(1 << i)] for i in range(n) if (t >> i) & 1):
            mins.append("".join(str(i + 1) for i in range(n) if (t >> i) & 1))
    return " ".join(mins)

def cell(d, u):
    """d: ascending exact search (out/); u: descending upper-bound search (out_hi/) or None."""
    if d is None:
        return "-"
    if d.get("exact"):
        return str(d["size"])
    refuted = set(d["refuted"]) | set(u["refuted"] if u is not None else [])
    lo = 0
    while lo in refuted:
        lo += 1
    his = [x["size"] for x in (d, u) if x is not None and x["size"] is not None]
    hi = min(his) if his else None
    if hi is not None and hi == lo:
        return str(hi)
    return f"[{lo},{hi if hi is not None else '?'}]"

def load(key, sub="out"):
    fn = os.path.join(base, sub, key + ".json")
    return json.load(open(fn)) if os.path.exists(fn) else None

rows = []
for line in open(os.path.join(base, "..", "scripts", "jobs.txt")):
    name, n, tab = line.split()
    n = int(n)
    t = int(tab, 16)
    r = {k: (load(f"{name}_{k}"), load(f"{name}_{k}", "out_hi")) for k in ("f", "del", "f_mono", "del_mono")}
    rows.append((name, n, tab, minterms(n, t), r))

out = ["| f | n | table | minimal true sets | C(f) | AD(f) | C+(f) | AD+(f) |",
       "|---|---|---|---|---|---|---|---|"]
for name, n, tab, mins, r in rows:
    out.append(f"| {name} | {n} | {tab} | {mins} | {cell(*r['f'])} | {cell(*r['del'])} | "
               f"{cell(*r['f_mono'])} | {cell(*r['del_mono'])} |")
open(os.path.join(base, "table.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out))
