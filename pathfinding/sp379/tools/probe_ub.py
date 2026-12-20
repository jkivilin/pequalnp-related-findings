"""Probe: is a satisfiable call with spare gates fast? Usage: probe_ub.py TABLE_HEX CAP "l,q,k" ...
Prints (job, result, seconds, gates); gates = [[wires, lookup table as an integer], ...] when SAT."""
import os
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lut  # noqa: E402

t, cap = int(sys.argv[1], 16), float(sys.argv[2])
jobs = []
for a in sys.argv[3:]:
    l, q, k = a.split(",")
    jobs.append((int(l), None if q == "-" else int(q), int(k)))


def run(j):
    l, q, k = j
    res, gates, dt = lut.call(t, 8, k, l, q, range(256), cap)
    if res == "SAT":
        assert lut.evaluate(gates, 8) == t
    return j, res, round(dt, 1), gates


with ThreadPoolExecutor(len(jobs)) as ex:
    for r in ex.map(run, jobs):
        print(r, flush=True)
