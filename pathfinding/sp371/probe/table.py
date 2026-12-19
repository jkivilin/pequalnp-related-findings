"""table.py PREFIX [--quiet] : one line per result file out/PREFIX*.json, then a summary.
B = glue model 1 (one-variable-removed thresholds free), B2 = model 2 (also two removed).
"*" marks a value that is only an upper bound (some smaller size was not decided)."""
import json, glob, sys
from collections import Counter
quiet = "--quiet" in sys.argv
rows = []
for f in sorted(glob.glob(f"out/{sys.argv[1]}*.json")):
    rows.append(json.load(open(f)))
def s(x):
    return "?" if x is None or x["size"] is None else (str(x["size"]) + ("*" if x["open"] else ""))
def exact(x):
    return x is not None and x["size"] is not None and not x["open"]
hist1 = Counter(); hist2 = Counter(); n_exact1 = n_exact2 = 0; ext1 = []; ext2 = []; inc = 0
if not quiet:
    print("tag        nA nB | La  Lb  | B   B2  | B-(La+Lb) B2-(La+Lb) B2-max")
for d in rows:
    la, lb, g, g2 = d.get("La"), d.get("Lb"), d.get("glue"), d.get("glue2")
    if g is None:
        inc += 1; continue
    d1 = d2 = dm = ""
    if exact(la) and exact(lb) and exact(g):
        d1 = g["size"] - la["size"] - lb["size"]; hist1[d1] += 1; n_exact1 += 1
        ext1.append((d1, d["tag"], la["size"], lb["size"], g["size"]))
    la2, lb2 = d.get("La2"), d.get("Lb2")
    if exact(la2) and exact(lb2) and exact(g2):
        d2 = g2["size"] - la2["size"] - lb2["size"]; hist2[d2] += 1; n_exact2 += 1
        dm = g2["size"] - max(la2["size"], lb2["size"])
        ext2.append((d2, d["tag"], la2["size"], lb2["size"], g2["size"]))
    if not quiet:
        print(f"{d['tag']:10} {d['nA']:>2} {d['nB']:>2} | {s(la):>3} {s(lb):>3} | {s(g):>3} {s(g2):>3} | "
              f"{d1:>6} {d2:>8} {dm:>6}")
print()
print("files", len(rows), "incomplete", inc)
print("model 1: all exact", n_exact1, " histogram of B-(La+Lb):", sorted(hist1.items()))
print("   top:", sorted(ext1, reverse=True)[:5])
print("model 2: all exact", n_exact2, " histogram of B2-(La2+Lb2):", sorted(hist2.items()))
print("   top:", sorted(ext2, reverse=True)[:5])
big = [d for d in rows if exact(d.get("La")) and exact(d.get("Lb"))]
if big:
    print("largest La or Lb among exact:", max(max(d["La"]["size"], d["Lb"]["size"]) for d in big))
