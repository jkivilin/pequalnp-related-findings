"""Stage B1: MCSP on 8-bit truth tables (n = 3) in bounded-fan-in gate models.

Inner measure: full-binary-basis size C(f) of each 3-input function f (lut.synth, l = 2; projections and
constants 0). MCSP_3[s] is the 8-input function "C(f) <= s" of the table f. For each non-constant
MCSP_3[s] and two controls (parity of 8 bits; a random function with as many ones as the middle
MCSP_3[s]) the script asks for the smallest circuit in: B2 (l=2), gates of fan-in 3, of fan-in 4, and
B2 plus q gates of fan-in l for (l,q) in (3,1), (4,1), (4,2).

Usage: b1.py OUT.jsonl [--cap SECONDS] [--kmax K] [--threads T] [--only-mid]
"""
import argparse
import json
import os
import random
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lut  # noqa: E402

MODELS = [("B2", 2, None), ("fanin3", 3, None), ("fanin4", 4, None),
          ("B2+1x3", 3, 1), ("B2+1x4", 4, 1), ("B2+2x4", 4, 2)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--cap", type=float, default=120)
    ap.add_argument("--kmax", type=int, default=16)
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--only-mid", action="store_true")
    o = ap.parse_args()
    inner = {}
    for f in range(256):
        rec = lut.synth(f, 3, 2, None, 600, 10)
        assert rec["size"] is not None
        inner[f] = rec["size"]
    hist = {}
    for f, c in inner.items():
        hist[c] = hist.get(c, 0) + 1
    print("inner B2 sizes of 3-input functions:", sorted(hist.items()), flush=True)
    funcs = {}
    for s in range(max(hist)):                       # s = max gives the constant 1
        funcs[f"MCSP3[{s}]"] = sum(1 << f for f in range(256) if inner[f] <= s)
    mid = sorted(funcs, key=lambda k: abs(bin(funcs[k]).count("1") - 128))[0]
    rng = random.Random(379)
    ones = set(rng.sample(range(256), bin(funcs[mid]).count("1")))
    funcs["parity8"] = sum(1 << r for r in range(256) if bin(r).count("1") & 1)
    funcs[f"random8(weight of {mid})"] = sum(1 << r for r in ones)
    if o.only_mid:
        funcs = {mid: funcs[mid]}
    jobs = [(name, t, m) for name, t in funcs.items() for m in MODELS]

    def run(job):
        name, t, (mname, l, q) = job
        rec = lut.synth(t, 8, l, q, o.cap, o.kmax)
        rec.update(function=name, model=mname, ones=bin(t).count("1"), depends=len(lut.depends(t, 8)),
                   table=hex(t))
        return rec

    with ThreadPoolExecutor(o.threads) as ex, open(o.out, "a") as fo:
        for rec in ex.map(run, jobs):
            fo.write(json.dumps(rec) + "\n")
            fo.flush()
            print(rec["function"], rec["model"], "ones", rec["ones"], "dep", rec["depends"], "lower", rec["lower"],
                  "size", rec["size"], "log", rec["log"][-3:], flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
