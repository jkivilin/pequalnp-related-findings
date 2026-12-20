"""Stage B2 (probe): MCSP on 16-bit truth tables (n = 4), gates of fan-in l, counterexample-guided SAT.

Inner measure: the exact AND/OR/NOT sizes of side-project376_workdir/out/lib4.json (NOT gates counted;
projections 0; the two constants are given size 2 here, x AND NOT x). Thresholds s <= 9 only: every table
without an exact size in that library has a proven lower bound >= 10, so MCSP_4[s] is determined.
Usage: b2.py LIB4.json OUT.jsonl S CAP  ->  for MCSP_4[S] and parity16: models fan-in 4, 5, 6 (lower bounds
from the dependency count upward, each call capped).
"""
import json
import os
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lut  # noqa: E402


def main():
    libp, out, s, cap = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4])
    lib = json.load(open(libp))
    assert s <= 9
    yes = 0
    counts = {}
    for t in range(1 << 16):
        e = lib[str(t)]
        if e.get("constant"):
            c = 2
        elif e["size"] is not None:
            c = e["size"]
        else:
            assert e["lower"] >= 10
            c = None
        if c is not None:
            counts[c] = counts.get(c, 0) + 1
        if c is not None and c <= s:
            yes |= 1 << t
    print("tables per inner size (exact ones):", sorted(counts.items()), flush=True)
    funcs = {f"MCSP4[{s}]": yes, "parity16": sum(1 << r for r in range(1 << 16) if bin(r).count("1") & 1)}
    jobs = [(n, t, l) for n, t in funcs.items() for l in (4, 5, 6)]

    def run(job):
        name, t, l = job
        rec = lut.synth(t, 16, l, None, cap, 8, cegar=True)
        rec.update(function=name, model=f"fanin{l}", ones=bin(t).count("1"), depends=len(lut.depends(t, 16)))
        rec.pop("gates")
        return rec

    with ThreadPoolExecutor(3) as ex, open(out, "a") as fo:
        for rec in ex.map(run, jobs):
            fo.write(json.dumps(rec) + "\n")
            fo.flush()
            print(rec, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
