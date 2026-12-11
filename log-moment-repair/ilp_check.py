"""Cross-check of the undo fixtures with an ILP (HiGHS): exact minimum number of signed flips."""
import sys, json, math, time, numpy as np
from lib94 import *
for fn in sys.argv[2:]:
    fx = json.load(open(fn)); k = fx['k']; n = fx['n_free']; t = fx['t']
    X = cube(n); A = moment_matrix(X, t)
    b0 = X.sum(axis=1) % 2
    d = fx['sign'] * A[:, 0]          # x* = 0...0 is the first point
    t0 = time.time(); h, y, st = repair(A, b0, d, time_limit=float(sys.argv[1]))
    lp, _, _ = repair(A, b0, d, integer=False)
    print(f"{fx['name']}: |Z|={len(X)} m={A.shape[0]} LP={lp:.3f} ILP min={h} ({st}, {time.time()-t0:.0f}s) fixture says {fx['min_flips']}", flush=True)
