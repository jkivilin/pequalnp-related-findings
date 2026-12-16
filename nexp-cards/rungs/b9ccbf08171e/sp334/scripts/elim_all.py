#!/usr/bin/env python3
"""Run elim.run on every n in [NMIN, NMAX] that has surviving patterns; summary per n."""
import sys, io, contextlib
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elim import run, patterns_with  # noqa: E402
args = [a for a in sys.argv[1:] if not a.startswith('--')]
nmin, nmax = int(args[0]), int(args[1])
bad = []
for n in range(nmin, nmax + 1):
    labels = [d for d in range(2, n) if n % d == 0 and n // d >= 3]
    if not patterns_with(n, labels):
        continue
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        res = run(n, verbose=False)
    out = buf.getvalue().strip().splitlines()
    print(f"n={n}: {out[-1]}", flush=True)
    if res:
        bad.append(n)
print("# not eliminated:", bad)
