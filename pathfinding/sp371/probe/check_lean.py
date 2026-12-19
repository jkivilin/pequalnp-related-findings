"""check_lean.py : rerun a sample of finished n = 5, 6 instances with --lean and compare all six
sizes with the pair-encoding results in out/. Usage: check_lean.py COUNT"""
import json, glob, random, subprocess, sys, os
PY = "/home/jussi/sources/pequalnp/pnp-tools/venv/bin/python3"
files = sorted(glob.glob("out/G5_????.json")) + sorted(glob.glob("out/G6_????.json")) + sorted(glob.glob("out/G6_????m?.json"))
random.Random(1).shuffle(files)
os.makedirs("test_lean", exist_ok=True); bad = 0; n = 0
for f in files[:int(sys.argv[1])]:
    d = json.load(open(f))
    subprocess.run([PY, "-I", "glue.py", str(d["n"]), str(d["a"]), d["tag"], d["A"], d["B"], "test_lean",
                    "--cap", "300", "--two", "--lean"], check=True, stdout=subprocess.DEVNULL)
    e = json.load(open(f"test_lean/{d['tag']}.json")); n += 1
    for k in ("La", "Lb", "glue", "La2", "Lb2", "glue2"):
        if d[k]["size"] != e[k]["size"] or e[k]["open"]:
            bad += 1; print("MISMATCH", d["tag"], k, d[k]["size"], e[k]["size"], e[k]["open"])
print("compared", n, "instances x 6 sizes; mismatches", bad)
