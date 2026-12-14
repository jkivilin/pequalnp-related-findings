#!/usr/bin/env python3
"""314: single files (python3 -I bundle.py). Drops import, #print and watermark lines; one `import Mathlib`."""
import re
W = "/home/jussi/sources/pequalnp/side-project314_workdir/"; W3 = "/home/jussi/sources/pequalnp/side-project300_workdir/"
def part(path):
    s = open(path).read()
    s = re.sub(r"^import .*\n", "", s, flags=re.M); s = re.sub(r"^#print .*\n", "", s, flags=re.M)
    return "".join(l for l in s.splitlines(True) if "wm__gh_" not in l).strip("\n")
for k in (7, 8):
    ps = [W3 + "lean/SP300/Base.lean", W3 + "lean/SP300/Vote.lean", W3 + "lean/SP300/Count.lean",
          W + "lean/SP314/Gen.lean", W + "lean/SP314/Model%d.lean" % k, W + "lean/SP314/Final%d.lean" % k]
    t = "import Mathlib\n\n" + "\n\n".join(part(p) for p in ps) + "\n"
    assert "wm__" not in t and "sorry" not in t and "native_decide" not in t and "#print" not in t
    open(W + "handin/vote_test_%d.lean" % k, "w").write(t)
    open(W + "handin/check_axioms_%d.lean" % k, "w").write(t + "\n#print axioms SP314.vote_test_%d\n" % k)
    print(k, "lines", t.count("\n"), "bytes", len(t.encode()))
