#!/usr/bin/env python3
"""Side project 248 (mine): the strict-case toy of d_theorem.py (uniform upper-triangular 3x3, nested
thresholds at the table prices .137, 1.55, 3 plus the constant) at larger b.  Exact block-symmetric
reduction of the word-cover LP, vectorized coefficients in log space.  Float (HiGHS), illustration only."""
import math
import time

import numpy as np
from scipy.optimize import linprog
from scipy.special import gammaln

probs = np.array([1, 17, 38, 8]) / 64
vals = np.array([0, 1, 2, 3])
prices = np.array([0, .137, 1.55, 3.0])
mu = float(probs @ vals)
q = np.array([1.0] + [probs[i:].sum() for i in range(1, 4)])
lc = lambda n, k: gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)


def comps(b, k):
    if k == 1:
        yield (b,)
        return
    for i in range(b + 1):
        for rest in comps(b - i, k - 1):
            yield (i,) + rest


for b in (24, 30, 36, 42, 48):
    t0 = time.time()
    W = np.array([w for w in comps(b, 4) if w[1] * .137 + w[2] * 1.55 + w[3] * 3 <= b + 1e-12], dtype=float)
    Cl = np.array([k for k in comps(b, 4) if k[0] == 0], dtype=float)
    n0, n1, n2, n3 = W.T
    logtot = gammaln(b + 1) - gammaln(n0 + 1) - gammaln(n1 + 1) - gammaln(n2 + 1) - gammaln(n3 + 1)
    logq = n1 * math.log(q[1]) + n2 * math.log(q[2]) + n3 * math.log(q[3])
    A = np.zeros((len(Cl), len(W)))
    rhs = np.zeros(len(Cl))
    for ci, (_, k1, k2, k3) in enumerate(Cl):
        rhs[ci] = math.exp(k1 * math.log(1 / mu) + k2 * math.log(2 / mu) + k3 * math.log(3 / mu))
        a3 = k3
        a2 = k3 + k2 - n3
        a1 = k3 + k2 + k1 - n3 - n2
        ok = (n3 <= a3) & (n2 <= a2) & (n1 <= a1)
        lv = np.where(ok, lc(a3, np.minimum(n3, a3)) + lc(np.maximum(a2, 0), np.minimum(n2, np.maximum(a2, 0)))
                      + lc(np.maximum(a1, 0), np.minimum(n1, np.maximum(a1, 0))), -np.inf)
        A[ci] = np.where(ok, np.exp(lv - logtot - logq), 0.0)
    res = linprog(np.ones(len(W)), A_ub=-A, b_ub=-rhs, bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    print(f"b={b}: C_b = {res.fun:.6f}, C_b^(1/b) = {res.fun ** (1 / b):.6f}  ({len(W)} word types, "
          f"{len(Cl)} class types, {time.time() - t0:.0f} s)", flush=True)
