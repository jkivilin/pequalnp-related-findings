#!/usr/bin/env python3
"""Side project 247, item (4): float sanity check of the I-projection duality used in 20354516,
   min{D(L||B): sum_i L(X_i=a) = K r(a)} = sup_z K<r,z> - log E_B exp(sum_i z(X_i)),
including letters with r(a) = 0 (z(a) -> -inf).  Random full-support B on X^K, |X| = 3.
"""
import itertools

import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(5)


def D(L, B):
    m = L > 0
    return float(np.sum(L[m] * np.log(L[m] / B[m])))


def run(K, r, trial):
    X = len(r)
    pts = list(itertools.product(range(X), repeat=K))
    H = np.array([[sum(1 for c in p if c == a) for a in range(X)] for p in pts], dtype=float)
    B = rng.random(len(pts)) + 0.05
    B /= B.sum()
    sup = [a for a in range(X) if r[a] > 0]
    Y = np.array([all(r[c] > 0 for c in p) for p in pts])

    def g(zs, M=None):  # restricted dual (M=None) or full dual with z = -M off supp r
        z = np.full(X, -np.inf if M is None else -float(M), dtype=float)
        z[sup] = zs
        e = H @ np.where(np.isinf(z), 0, z)
        if M is None:
            Z = np.sum(B[Y] * np.exp(e[Y]))
        else:
            Z = np.sum(B * np.exp(e))
        return K * np.dot(np.array(r)[sup], zs) - np.log(Z)

    res = minimize(lambda zs: -g(zs), np.zeros(len(sup)), method="BFGS",
                   options={"gtol": 1e-12, "maxiter": 10000})
    zs = res.x
    z = np.zeros(X)
    z[sup] = zs
    Lst = np.where(Y, B * np.exp(H @ z), 0)
    Lst /= Lst.sum()
    hist = Lst @ H
    gstar = g(zs)
    # another feasible law: I-projection of a random law L0 onto the same linear family
    L0 = rng.random(len(pts)) + 0.05
    L0 /= L0.sum()
    res2 = minimize(lambda u: -(K * np.dot(np.array(r)[sup], u)
                                - np.log(np.sum(L0[Y] * np.exp((H[:, sup] @ u)[Y])))),
                    np.zeros(len(sup)), method="BFGS", options={"gtol": 1e-12})
    u = np.zeros(X)
    u[sup] = res2.x
    L1 = np.where(Y, L0 * np.exp(H @ u), 0)
    L1 /= L1.sum()
    segs = [D((1 - s) * Lst + s * L1, B) for s in np.linspace(0, 1, 11)]
    full = [g(zs, M) for M in (2, 5, 10, 20, 40)]
    print(f"K={K} r={np.round(r, 3).tolist()} trial {trial}: |hist(L*)-Kr|={np.abs(hist - K * np.array(r)).max():.1e}"
          f"  D(L*||B)={D(Lst, B):.10f}  dual={gstar:.10f}  |L1 hist err|={np.abs(L1 @ H - K * np.array(r)).max():.1e}"
          f"  min over segment L*..L1 attained at s=0: {min(segs) >= segs[0] - 1e-12}")
    print("     full-z dual with z=-M off supp r, M=2,5,10,20,40:", [f"{v:.10f}" for v in full])
    ok = abs(D(Lst, B) - gstar) < 1e-6 and np.abs(hist - K * np.array(r)).max() < 1e-7 \
        and all(full[i] <= full[i + 1] + 1e-12 for i in range(4)) and full[-1] <= gstar + 1e-9 \
        and gstar - full[-1] < 1e-6 and min(segs) >= segs[0] - 1e-12
    return ok


allok = True
for K in (2, 3, 4):
    for trial in range(3):
        for r in ([0.5, 0.5, 0.0], [0.25, 0.0, 0.75], list(rng.dirichlet([1, 1, 1]))):
            allok &= run(K, r, trial)
print("ALL OK" if allok else "FAILURE")
