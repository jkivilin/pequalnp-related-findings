"""Summarize sepdim result logs into one table (stdout)."""
import re
import sys

rows = []
for path in sys.argv[1:]:
    cur = None
    for line in open(path):
        line = line.strip()
        if line.startswith("==="):
            m = re.match(r"=== (.*) B=(\d+)", line)
            cur = {"spec": m.group(1), "B": int(m.group(2)), "sep": {}, "tests": {}}
            rows.append(cur)
        elif line.startswith("V ") and cur is not None:
            f = line.split()
            d = dict(zip(f[0::2], f[1::2]))
            cur.update(v=int(d["V"]), N=int(d["N"]), refuted=int(d["refuted"]), complete=int(d["complete"]),
                       time=float(d["time"]))
        elif line.startswith("k ") and cur is not None:
            f = line.split()
            cur["sep"][int(f[1])] = (int(f[3]), int(f[7]))
        elif line.startswith("test ") and cur is not None:
            f = line.split()
            cur["tests"][f[1]] = (int(f[3]), int(f[7]))
for r in rows:
    if "v" not in r:
        print(r["spec"], "B", r["B"], "NO RESULT")
        continue
    seps = " ".join(f"{k}:{s}/{n}" for k, (n, s) in sorted(r["sep"].items()))
    tests = " ".join(f"{t}:{'sep' if c == 0 else 'meets(' + str(c) + ')'}" for t, (u, c) in r["tests"].items())
    print(f"{r['spec']:22s} v={r['v']:2d} B={r['B']:2d} refuted={r['refuted']} complete={r['complete']} "
          f"t={r['time']:.1f}s | sep(k)/nML: {seps} | {tests}")
