#!/usr/bin/env python3
"""Self-contained apart from the oracle binary built from k3_oracle.c in this directory.
python3 -I s1_k3.py n [ilp_seconds]. Exact minimum hitting set for class K3 = {phi o diag(B,B,B)} by lazy ILP:
solve min |H| on the collected images, ask the exhaustive oracle k3_oracle for images avoiding H, add a random
selection of them, repeat. No avoiding image => the ILP optimum is the exact minimum over the class.
If the ILP hits its time limit, the incumbent is used as the next candidate; the dual bound printed each round is
a valid lower bound for the whole class (it bounds the problem on a subset of the images)."""
import sys, os, subprocess, random, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

POLY = {2: 0x7, 3: 0xb, 4: 0x13}
HERE = os.path.dirname(os.path.abspath(__file__))


def gf_mul(a, b, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= POLY[n]
    return r


def image_points(n, cols, r1, r2, r3, M):
    q = 1 << n; m = q - 1; N3 = 1 << (3 * n); v = np.arange(1, N3)
    def dot(r):
        return M[r & m, v & m] ^ M[(r >> n) & m, (v >> n) & m] ^ M[r >> (2 * n), v >> (2 * n)]
    Bt = np.zeros(q, dtype=np.int64)
    for x in range(q):
        for i in range(n):
            if x >> i & 1: Bt[x] ^= cols[i]
    Bi = np.zeros(q, dtype=np.int64); Bi[Bt] = np.arange(q)
    X, Y, Z = dot(r1), dot(r2), dot(r3)
    return v[Z == Bt[Bi[X] & Bi[Y]]]


def oracle(n, H, limit):
    p = subprocess.run([os.path.join(HERE, "k3_oracle"), str(n), str(limit)],
                       input=" ".join(map(str, H)) + "\n", capture_output=True, text=True, check=True)
    out = []
    for line in p.stdout.splitlines():
        if line.startswith("AVOID"):
            w = list(map(int, line.split()[1:])); out.append((w[:n], w[n], w[n + 1], w[n + 2]))
    return out


def solve(nv, cons, tl):
    rows, cols = [], []
    for i, c in enumerate(cons):
        rows += [i] * len(c); cols += list(c)
    A = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(cons), nv))
    res = milp(np.ones(nv), constraints=LinearConstraint(A, lb=1, ub=np.inf), integrality=np.ones(nv),
               bounds=Bounds(0, 1), options={"disp": False, "time_limit": tl})
    lp = milp(np.ones(nv), constraints=LinearConstraint(A, lb=1, ub=np.inf), bounds=Bounds(0, 1))
    h = np.flatnonzero(res.x > 0.5) if res.x is not None else None
    return h, res.status, getattr(res, "mip_dual_bound", None), lp.fun


if __name__ == "__main__":
    n = int(sys.argv[1]); tl = float(sys.argv[2]) if len(sys.argv) > 2 else 600.0
    q = 1 << n; nv = 1 << (3 * n); rng = random.Random(2)
    M = np.array([[gf_mul(a, b, n) for b in range(q)] for a in range(q)], dtype=np.int64)
    cons = []; H = []; t0 = time.time(); rnd = 0
    while True:
        found = oracle(n, H, 3000)
        if not found:
            print("K3 n=%d: hitting set of %d points certified by the exhaustive oracle (exact minimum if the last"
                  " ILP round was optimal); %d constraints; %.1fs" % (n, len(H), len(cons), time.time() - t0)); break
        for f in rng.sample(found, min(150, len(found))):
            cons.append(image_points(n, *f, M))
        h, st, dual, lp = solve(nv, cons, tl); rnd += 1
        if h is None:
            print("K3 n=%d: ILP time limit at round %d without incumbent; dual bound %s" % (n, rnd, dual)); break
        H = [int(x) for x in h]
        print("round %d: %d constraints, ILP %s %d (dual bound %s), LP %.3f, %.1fs"
              % (rnd, len(cons), "opt" if st == 0 else "incumbent", len(H), dual, lp, time.time() - t0), flush=True)
    m = q - 1
    print("H:", " ".join("(%d,%d,%d)" % (v & m, (v >> n) & m, v >> (2 * n)) for v in sorted(H)))
