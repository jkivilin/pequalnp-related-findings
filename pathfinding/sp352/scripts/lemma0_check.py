"""Floating-point sanity check of Lemma 0 (THEOREMS.md Section 0) with L = 1 (M = 2, |I| = 2, |K| <= 4), exact
inner minimum by enumeration of all J with |J| <= 2. Lemma 0's proof uses only Phi_{A'}(w) >= lam1 - E0, so
(i)-(iii) are tested on every sampled unit w with that property (not only on maximisers), and Step 1
(Phi_{A'}(u) >= lam1 - E0 for u = v_{-I}/||v_{-I}||) is tested directly. Evidence, not proof.
usage: python3 -I lemma0_check.py q n trials seed
"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from edge_stats import random_regular  # noqa: E402


def phi_exact(Ap, w):
    y = Ap @ w
    base = float(np.real(np.vdot(w, y)))
    d1 = -2.0 * np.real(np.conj(w) * y)            # single deletions (zero diagonal)
    best = min(0.0, d1.min())
    P = d1[:, None] + d1[None, :] + 2.0 * np.real(np.conj(w)[:, None] * Ap * w[None, :])
    iu = np.triu_indices(len(w), 1)
    best = min(best, P[iu].min())
    return base + best


def main():
    q, n, trials, seed = map(int, sys.argv[1:5])
    rng = np.random.default_rng(seed)
    zeta = np.exp(2j * np.pi / q)
    stats = dict(cases=0, step1_fail=0, tested=0, i_fail=0, ii_fail=0, iii_fail=0, max_ratio_i=0.0)
    for _ in range(trials):
        E = random_regular(n, 3, rng)
        c = rng.integers(0, q, size=len(E))
        A = np.zeros((n, n), dtype=complex)
        A[E[:, 0], E[:, 1]] = zeta ** c; A[E[:, 1], E[:, 0]] = np.conj(zeta ** c)
        w_, V = np.linalg.eigh(A)
        lam1, lam2, v = w_[-1], w_[-2], V[:, -1]
        g = lam1 - lam2
        mu = np.sort(np.abs(v) ** 2)[-4:].sum()
        E0 = (2 * lam1 + 3) * mu
        if E0 >= lam1:
            continue
        stats["cases"] += 1
        e = rng.integers(len(E)); a, b = E[e]
        Ap = A.copy(); newc = (c[e] + rng.integers(1, q)) % q
        Ap[a, b] = zeta ** newc; Ap[b, a] = np.conj(zeta ** newc)
        I = [a, b]
        u = v.copy(); u[I] = 0; u /= np.linalg.norm(u)
        if phi_exact(Ap, u) < lam1 - E0 - 1e-12:
            stats["step1_fail"] += 1
        cands = [u, np.linalg.eigh(Ap)[1][:, -1]]
        for s in (0.02, 0.05, 0.1, 0.2, 0.3):
            for _k in range(40):
                z = rng.standard_normal(n) + (1j * rng.standard_normal(n) if q > 2 else 0)
                cands.append(v + s * z / np.sqrt(n))
        for w in cands:
            w = w / np.linalg.norm(w)
            if phi_exact(Ap, w) < lam1 - E0:
                continue
            stats["tested"] += 1
            x = w.copy(); x[I] = 0
            ph = np.vdot(v, x); om = np.conj(ph) / abs(ph) if abs(ph) > 0 else 1.0
            wt = om * w; x = om * x
            aa = np.linalg.norm(wt[I]) ** 2; t = abs(np.vdot(v, x)) ** 2; bb = np.linalg.norm(x) ** 2 - t
            lhs = lam1 * aa + g * bb
            stats["max_ratio_i"] = max(stats["max_ratio_i"], lhs / E0)
            if lhs > E0 + 1e-10:
                stats["i_fail"] += 1
            if np.linalg.norm(x - v) ** 2 > min(aa + 2 * bb, max(E0 / lam1, 2 * E0 / g)) + 1e-10 or aa + 2 * bb > max(E0 / lam1, 2 * E0 / g) + 1e-10:
                stats["ii_fail"] += 1
            if np.linalg.norm(wt - v) ** 2 > 2 * (aa + bb) + 2 * np.sqrt(mu * aa) + 1e-10:
                stats["iii_fail"] += 1
    print(f"q={q} n={n} trials={trials}: " + ", ".join(f"{k}={v:.4g}" if isinstance(v, float) else f"{k}={v}" for k, v in stats.items()))


if __name__ == "__main__":
    main()
