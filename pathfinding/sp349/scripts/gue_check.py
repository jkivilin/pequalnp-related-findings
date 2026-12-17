"""Numerical look at the spectral event (5.2)-(5.3) of Xiao, arXiv 2612.22450, for the normalized GUE of
Section 5.1, and at the deletion estimate used in Lemma 5.1. Floating point; a sanity look, not a proof.
For each b: fraction of samples with lambda_1 >= 1, ||A|| <= 4, lambda_1 - lambda_2 >= b^(-3/4),
||v||_inf <= b^(-1/2) log b, #{i: |v_i| < b^(-1/2-1/100)} <= b^(1-1/100); and the largest observed ratio
(lambda_1 - v_Kbar^* A v_Kbar) / ||v_K||^2 over random K of size 2L, L = floor(b^(1/100)) (claimed <= 12).
"""
import numpy as np, sys
rng = np.random.default_rng(349)
for b, reps in ((100, 200), (400, 100), (1000, 30)):
    ok = dict(l1=0, norm=0, gap=0, inf=0, small=0, all=0); worst = 0.0; gaps = []
    for _ in range(reps):
        X = rng.standard_normal((b, b)); Y = rng.standard_normal((b, b))
        Z = (X + 1j * Y) / np.sqrt(2 * b); A = np.triu(Z, 1); A = A + A.conj().T
        A[np.diag_indices(b)] = rng.standard_normal(b) / np.sqrt(b)
        w, V = np.linalg.eigh(A); l1, l2 = w[-1], w[-2]; v = V[:, -1]
        c = [l1 >= 1, max(abs(w[0]), abs(w[-1])) <= 4, l1 - l2 >= b ** -0.75,
             np.abs(v).max() <= b ** -0.5 * np.log(b), (np.abs(v) < b ** (-0.5 - 0.01)).sum() <= b ** 0.99]
        for k, t in zip(("l1", "norm", "gap", "inf", "small"), c): ok[k] += bool(t)
        ok["all"] += all(c); gaps.append((l1 - l2) * b ** (2 / 3))
        L = max(1, int(b ** 0.01))
        for _ in range(20):
            K = rng.choice(b, size=2 * L, replace=False); vk = v.copy(); vk[K] = 0
            loss = l1 - np.real(vk.conj() @ A @ vk); nk = np.sum(np.abs(v[K]) ** 2)
            worst = max(worst, loss / nk)
    print(f"b={b}: samples {reps}; fractions " + ", ".join(f"{k}={ok[k]/reps:.2f}" for k in ok) +
          f"; median b^(2/3)*gap = {np.median(gaps):.2f}; max deletion ratio = {worst:.2f}")
