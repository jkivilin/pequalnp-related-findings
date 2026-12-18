"""T1/T2: best constants for Gaussian-like coordinates (floating point evaluation of explicit formulas).

Theorem A (q = 2, THEOREMS.md Section 1): c is L-good if
    tau + 2L/n + 4 (2 lam1 + Delta) mu / (g eps0^2) <= 1/20          (g <= lam1 assumed, lam1 >= 1)
Theorem B (q >= 3, THEOREMS.md Section 2): deterministic part
    tau + q beta/pi + t0 + 2L/n + 4 (2 lam1 + Delta) mu / (g eps0^2 sin^2(beta/2)) <= 1/20,
  and failure probability over (alpha, theta) at most
    h0^2 + exp(L Lam - h0^2 sin^2(q beta/2) / ((1+2q)^2 etaH^2)) + exp(-2 n t0^2),
  etaH^2 = 2 (2 lam1 + Delta) mu / g + 2 sqrt(mu (2 lam1 + Delta) mu / lam1),  Lam = ln(1 + (q-1) m).
Gaussian-like input: tau(eps0) = P(|Z| < eps0) and mu = mass of the 4L largest of n normalised squared
Gaussian coordinates, mu = (4L/n) rho(4L/n), real: rho(p) = 1 + 2 z phi(z)/p with P(|Z| > z) = p;
complex (E|Z|^2 = 1): rho(p) = 1 + ln(1/p), tau = 1 - exp(-eps0^2).
Gap g = gamma0 n^(-2/3), lam1 = 2 sqrt(2), Delta = 3.
"""
import math
from statistics import NormalDist
from scipy.special import erfcinv

N01 = NormalDist()
DELTA, LAM1 = 3, 2 * math.sqrt(2)
C0 = 2 * LAM1 + DELTA


def tau_real(e):
    return math.erf(e / math.sqrt(2))


def tau_cplx(e):
    return 1 - math.exp(-e * e)


def rho_real(p):
    z = math.sqrt(2) * float(erfcinv(p))
    return 1 + 2 * z * math.exp(-z * z / 2) / math.sqrt(2 * math.pi) / p


def rho_cplx(p):
    return 1 + math.log(1 / p)


def best_f(tau):
    """max over eps0 of (1/20 - tau(eps0)) eps0^2, by golden-section on a bracket."""
    best = (0, 0)
    for i in range(1, 20001):
        e = i * 1e-5
        f = (0.05 - tau(e)) * e * e
        if f > best[0]:
            best = (f, e)
    return best


def lmax_A(n, gamma0, eps0, tau):
    g = gamma0 * n ** (-2 / 3)
    def ok(L):
        mu = 4 * L / n * rho_real(4 * L / n)
        return tau(eps0) + 2 * L / n + 4 * C0 * mu / (g * eps0 ** 2) <= 0.05
    return bisect(ok, n)


def lmax_351(n, gamma0):
    # 351 Theorem 3 with sup-norm n^(-1/2+gamma), n^(2 gamma) = 2 ln n, tau = 1/200 (eps0 from real Gaussian)
    eps0 = N01.inv_cdf(0.5 + 0.0025)
    return math.floor(eps0 ** 2 * gamma0 * n ** (1 / 3) / (5400 * DELTA * 2 * math.log(n)))


def bisect(ok, n):
    if not ok(1):
        return 0
    lo, hi = 1, 2
    while hi < n / 8 and ok(hi):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid
    return lo


def lmax_B(n, q, gamma0, eps0, beta, h0sq, dU, t0):
    g = gamma0 * n ** (-2 / 3)
    m = DELTA * n / 2
    Lam = math.log(1 + (q - 1) * m)
    def ok(L):
        mu = 4 * L / n * rho_cplx(4 * L / n)
        E0 = C0 * mu
        det = tau_cplx(eps0) + q * beta / math.pi + t0 + 2 * L / n + 4 * E0 / (g * eps0 ** 2 * math.sin(beta / 2) ** 2)
        etaH2 = 2 * E0 / g + 2 * math.sqrt(mu * E0 / LAM1)
        prob_ok = h0sq * math.sin(q * beta / 2) ** 2 >= (1 + 2 * q) ** 2 * etaH2 * (L * Lam + math.log(1 / dU))
        return det <= 0.05 and prob_ok
    return bisect(ok, n)


def best_B(n, q, gamma0, h0sq=0.2, dU=0.04):
    t0 = n ** (-1 / 3)
    best = (0, None)
    for i in range(1, 60):
        eps0 = 0.005 * i
        for j in range(1, 60):
            beta = (math.pi / q) * 0.05 * j / 60
            L = lmax_B(n, q, gamma0, eps0, beta, h0sq, dU, t0)
            if L > best[0]:
                best = (L, (eps0, beta, q * beta / math.pi, tau_cplx(eps0)))
    return best


if __name__ == "__main__":
    fr, er = best_f(tau_real)
    fc, ec = best_f(tau_cplx)
    print("T1 optimum of (1/20 - tau(eps0)) eps0^2:")
    print(f"  real Gaussian    eps0* = {er:.4f}  tau* = {tau_real(er):.4f}  f* = {fr:.4e}  -> L <= f* gamma0 n^(1/3) / (16 (2 lam1 + Delta) rho) = {fr/(16*C0):.3e} gamma0 n^(1/3)/rho")
    print(f"  complex Gaussian eps0* = {ec:.4f}  tau* = {tau_cplx(ec):.4f}  f* = {fc:.4e}  -> {fc/(16*C0):.3e} gamma0 n^(1/3)/rho")
    print("  (351 Theorem 3, tau = 1/200: eps0 = %.5f, constant eps0^2/(5400 Delta) = %.3e with the sup-norm factor 2 ln n)"
          % (N01.inv_cdf(0.5025), N01.inv_cdf(0.5025) ** 2 / (5400 * DELTA)))
    gamma0 = 0.25
    print(f"\nL_max for gamma0 = {gamma0} (gap = gamma0 n^(-2/3)), Delta = 3, lam1 = 2 sqrt 2, Gaussian-like coordinates")
    print(f"{'n':>8} {'q=2 (Thm A)':>12} {'q=2 (351)':>10} {'q=3 (Thm B)':>12} {'q=5 (Thm B)':>12}   params q=3 (eps0, beta, q beta/pi, tau)")
    for k in (18, 21, 24, 27, 30, 36, 42, 48, 60):
        n = 10.0 ** k
        LA = lmax_A(n, gamma0, er, tau_real)
        L351 = lmax_351(n, gamma0)
        L3, p3 = best_B(n, 3, gamma0)
        L5, p5 = best_B(n, 5, gamma0)
        ps = "" if p3 is None else "(%.3f, %.4f, %.4f, %.4f)" % p3
        print(f"  1e{k:<4d} {LA:>12d} {L351:>10d} {L3:>12d} {L5:>12d}   {ps}", flush=True)
