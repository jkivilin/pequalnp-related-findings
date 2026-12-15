#!/usr/bin/env python3
"""Independent second check with sympy (Berkowitz determinant, exact).

For each of the 30 pair sets S: substitute 0 for every variable outside S,
expand det, and test whether the result is the zero polynomial.
Usage: python verify_sympy.py FILE.json
"""
import itertools
import json
import sys

import sympy as sp

P = range(5)
W = {(i, j): sp.Symbol("w%d%d" % (i, j)) for i in P for j in P if i < j}


def cell(c):
    if isinstance(c, str) and c.startswith("w"):
        i, j = sorted((int(c[1]), int(c[2])))
        return W[(i, j)]
    return sp.Rational(c)


rows = json.load(open(sys.argv[1]))
M = sp.Matrix([[cell(c) for c in r] for r in rows])
D = sp.expand(M.det(method="berkowitz"))
print("det has %d terms" % len(sp.Add.make_args(D)))
ok = True
for v in P:
    S = {e for e in W if v in e}
    val = sp.expand(D.subs({W[e]: 0 for e in W if e not in S}))
    print("star %d:" % v, "zero" if val == 0 else "NONZERO")
    ok &= val == 0
for e, f in itertools.combinations(W, 2):
    if set(e) & set(f):
        continue
    val = sp.expand(D.subs({W[g]: 0 for g in W if g not in (e, f)}))
    ok &= val != 0
    if val == 0:
        print("matching", e, f, "ZERO")
for t in itertools.combinations(P, 3):
    S = set(itertools.combinations(t, 2))
    val = sp.expand(D.subs({W[g]: 0 for g in W if g not in S}))
    ok &= val != 0
    if val == 0:
        print("triangle", t, "ZERO")
print("SYMPY RESULT:", "PASS" if ok else "FAIL")
