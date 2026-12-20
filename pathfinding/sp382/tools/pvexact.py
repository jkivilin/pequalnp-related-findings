"""Exact product of valences PV(f) up to a cap P for all 4-input functions (De Morgan formulas).

Universe U = leaf vectors v in N^4 with prod(max(v_i, 1)) <= P (closed under taking smaller vectors).
G[v] = functions with a formula whose leaf vector is <= v componentwise; N[v] = functions in G[v] that are in
no G[v - e_i] (their Pareto-minimal vectors). cand[v] = all g AND h, g OR h with g in N[u], h in N[w],
u + w = v. Then G[v] = cand[v] united with the G[v - e_i]: if f = g op h has vectors u, w exactly, take
Pareto-minimal u' <= u, w' <= w of g, h; f is in cand[u' + w'] and u' + w' <= v.
For f depending on all four variables every achievable vector is >= 1, so
PV(f) = min{prod v : v in U, v >= 1, f in G[v]} if that set is nonempty, and PV(f) > P otherwise.
Usage: pvexact.py P OUT.npy   (OUT[f] = PV(f) if <= P else 0)
"""
import itertools
import sys
import time

import numpy as np

n, R, NF = 4, 16, 1 << 16
P = int(sys.argv[1])
full = NF - 1
proj = [sum(1 << r for r in range(R) if r >> i & 1) for i in range(n)]


def pm(v):
    p = 1
    for a in v:
        p *= max(a, 1)
    return p


U = [v for v in itertools.product(range(P + 1), repeat=n) if pm(v) <= P and sum(v) > 0]
U.sort(key=lambda v: (sum(v), v))
Uset = set(U)
print("cap", P, "vectors", len(U), "max sum", max(sum(v) for v in U), flush=True)
G, N = {}, {}
t0 = time.time()
work = 0
for idx, v in enumerate(U):
    acc = np.zeros(NF, dtype=bool)
    if sum(v) == 1:
        i = v.index(1)
        acc[proj[i]] = acc[full ^ proj[i]] = True
    for u in itertools.product(*[range(x + 1) for x in v]):
        w = tuple(a - b for a, b in zip(v, u))
        if sum(u) == 0 or sum(w) == 0 or u > w:
            continue
        A, B = N[u], N[w]
        if len(A) == 0 or len(B) == 0:
            continue
        work += len(A) * len(B)
        for lo in range(0, len(A), 512):
            blk = A[lo:lo + 512, None]
            acc[(blk & B[None, :]).ravel()] = True
            acc[(blk | B[None, :]).ravel()] = True
    acc[0] = acc[full] = False
    below = np.zeros(NF, dtype=bool)
    for i in range(n):
        if v[i] > 0:
            p = tuple(a - (1 if j == i else 0) for j, a in enumerate(v))
            if sum(p) > 0:
                below |= G[p]
    N[v] = np.nonzero(acc & ~below)[0].astype(np.uint32)
    G[v] = acc | below
    if idx % 200 == 0:
        print(idx, v, "new", len(N[v]), "pair work so far %.2e" % work, "%.0f s" % (time.time() - t0), flush=True)
pv = np.zeros(NF, dtype=np.uint16)
for v in U:
    if min(v) >= 1:
        prod = pm(v)
        m = G[v] & ((pv == 0) | (pv > prod))
        pv[m] = prod
np.save(sys.argv[2], pv)
print("done: functions with PV <= cap:", int((pv > 0).sum()), "pair work %.2e" % work, "%.0f s" % (time.time() - t0))
