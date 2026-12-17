"""Markdown tables for D3 from the sepdim logs: sep(k) at each B, densities, L_k / Match_k tests."""
import re
import sys
from math import comb

rows = []
for path in sys.argv[1:]:
    cur = None
    for line in open(path):
        line = line.strip()
        if line.startswith("==="):
            m = re.match(r"=== (.*) B=(\d+)", line)
            cur = {"spec": m.group(1), "B": int(m.group(2)), "sep": {}, "tests": {}}
            rows.append(cur)
        elif line.startswith("V ") and cur:
            f = line.split()
            d = dict(zip(f[0::2], f[1::2]))
            cur.update(v=int(d["V"]), refuted=int(d["refuted"]), complete=int(d["complete"]))
        elif line.startswith("k ") and cur:
            f = line.split()
            cur["sep"][int(f[1])] = (int(f[3]), int(f[7]))
        elif line.startswith("test ") and cur:
            f = line.split()
            cur["tests"][f[1]] = (int(f[3]), int(f[7]))
specs = []
for r in rows:
    if "v" in r and r["spec"] not in specs:
        specs.append(r["spec"])
print("| instance | v | PC refutation degree over F2 (exact) | sep(k) at the largest unrefuted B (k = 1, 2, ...) | max density sep(k)/C(v+k,k) | profile complete? |")
print("|---|---|---|---|---|---|")
for s in specs:
    rs = [r for r in rows if r["spec"] == s and "v" in r]
    ref = [r["B"] for r in rs if r["refuted"]]
    unref = [r for r in rs if not r["refuted"]]
    last = max(unref, key=lambda r: r["B"]) if unref else None
    v = rs[0]["v"]
    deg = str(min(ref)) if ref else f"> {max(r['B'] for r in rs)}"
    if last:
        seps = ", ".join(str(last["sep"][k][1]) for k in sorted(last["sep"]) if k >= 1)
        dens = ", ".join(f"{last['sep'][k][1] / comb(v + k, k):.3f}" for k in sorted(last["sep"]) if k >= 1)
        seps = f"B={last['B']}: " + seps
    else:
        seps = dens = "-"
    print(f"| {s} | {v} | {deg} | {seps} | {dens} | {'yes' if ref else 'no (stopped before refutation)'} |")
print()
print("| instance | B | test space | dim | dim(U cap C_B) | separated |")
print("|---|---|---|---|---|---|")
for r in rows:
    for t, (u, c) in r["tests"].items():
        print(f"| {r['spec']} | {r['B']} | {t} | {u} | {c} | {'yes' if c == 0 else 'no'} |")
