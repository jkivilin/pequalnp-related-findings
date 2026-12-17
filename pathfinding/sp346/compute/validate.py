"""Cross-check b2exact.py against the brute-force tables (brute_n3_L4.txt, brute_n4_L4.txt).
n = 3: all 256 functions. n = 4: every 23rd reached table (size <= 4) and the first 300 tables not
reached by 4 gates (the SAT tool must find no circuit of at most 4 gates for them)."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import b2exact as B
from pysat.solvers import Solver


def sat_size(n, f, smax, solver="cadical195"):
    triv, _ = B.trivial_size(n, f)
    if triv is not None:
        return triv
    for s in range(1, smax + 1):
        pool, cl, pairs = B.encode(n, f, s)
        with Solver(name=solver, bootstrap_with=cl) as S:
            if S.solve():
                circ = B.decode(n, s, pool, S.get_model(), pairs)
                assert all(B.evaluate(n, circ, t) == f[t] for t in range(1 << n))
                return s
    return None


def load(fn):
    d = {}
    for line in open(fn):
        t, s = line.split()
        d[int(t, 16)] = int(s)
    return d


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    bad = 0
    d3 = load(os.path.join(here, "brute_n3_L4.txt"))
    assert len(d3) == 256
    for t, s in sorted(d3.items()):
        f = [(t >> r) & 1 for r in range(8)]
        got = sat_size(3, f, 6)
        if got != s:
            bad += 1
            print("MISMATCH n=3", hex(t), s, got)
    print("n=3: 256 checked, mismatches", bad, flush=True)
    d4 = load(os.path.join(here, "brute_n4_L4.txt"))
    items = sorted(d4.items())[::23]
    for t, s in items:
        f = [(t >> r) & 1 for r in range(16)]
        got = sat_size(4, f, 5)
        if got != s:
            bad += 1
            print("MISMATCH n=4", hex(t), s, got)
    print("n=4 reached: %d checked" % len(items), flush=True)
    miss = [t for t in range(1 << 16) if t not in d4][:300]
    for t in miss:
        f = [(t >> r) & 1 for r in range(16)]
        got = sat_size(4, f, 4)
        if got is not None:
            bad += 1
            print("MISMATCH n=4 unreached", hex(t), got)
    print("n=4 unreached: %d checked (no circuit <= 4 gates)" % len(miss))
    print("TOTAL MISMATCHES", bad)


if __name__ == "__main__":
    main()
