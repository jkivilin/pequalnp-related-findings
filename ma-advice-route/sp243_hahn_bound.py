# Side project 243, post 20353597: certified upper bound on the per-block binomial MSE
#   mse_bin <= R * ||(K-lam)g||_rho^2 / gap^2,  R = max_t bin(t)/rho~(t) on the window,
# from the spectral argument of the post (no eigenvectors needed), for h up to 1e8.
# log-weights via cumulative sums of log1p ratios (relative error << 1e-9). Self-contained.
import math, sys
import numpy as np
from fractions import Fraction as Fr
P_, DL_, AL_ = Fr(998, 10000), Fr(7085, 100000), Fr(17, 10000)
def params(h):
    return math.floor(DL_ * h), math.floor(AL_ * h), math.floor(P_ * h)
def row(h):
    L, a, d = params(h)
    t = np.arange(0, L + 1, dtype=np.float64)           # rho, bin symmetric: use t >= 0
    # log rho(t)/rho(0): sum_{s<t} log[(L+s+1+a)/(L+s+1)] + log[(L-s)/(L-s+a)]
    s = t[:-1]
    inc = np.log1p(a / (L + s + 1)) - np.log1p(a / (L - s))
    lr = np.concatenate(([0.0], np.cumsum(inc)))
    # log bin(t)/bin(0) with bin(t) = C(h, h/2+t): ratio (h/2-s)/(h/2+s+1)
    hb = h // 2
    incb = np.log1p(-(2 * s + 1) / (hb + s + 1))
    lb = np.concatenate(([0.0], np.cumsum(incb)))
    w = np.where(t == 0, 1.0, 2.0)                       # multiplicity of +-t
    rho = np.exp(lr); Z = float(np.sum(w * rho))
    # log2 bin(0)/2^h via lgamma (single evaluation, abs err ~1e-7 relative to e^x)
    lb0 = math.lgamma(h + 1) - 2 * math.lgamma(hb + 1) - h * math.log(2)
    ratio = np.exp(lb0 + lb - lr) * Z                  # bin(t)/rho~(t)
    R = float(ratio.max())
    cmp_ok = bool(np.all(lb - lr <= 1e-9))               # bin(t)/bin(0) <= rho(t)/rho(0)
    lam = 2 * L * (L + a + 1)
    gap = (d + 1) * (d + 2 * a + 2) - lam
    # |(K-lam)g(t)|^2 = 4t^4 + 4(a+1)^2 t^2 - 8(a+1) t^3 g(t)g(t+1); g(t)g(t+1) = -(-1)^{w}... use exact pattern
    def gs(tt):
        ww = hb + tt
        return np.where(((ww * (ww - 1) // 2) % 2) == 1, -1.0, 1.0)
    ti = np.arange(-L, L + 1, dtype=np.int64)
    rho_full = np.exp(np.concatenate((lr[::-1], lr[1:])))
    tf = ti.astype(np.float64)
    resv = -2 * tf * tf * gs(ti) + 2 * (a + 1) * tf * gs(ti + 1)
    resn = float(np.sum(rho_full * resv * resv)) / Z
    m2 = float(np.sum(rho_full * tf ** 2)) / Z; m4 = float(np.sum(rho_full * tf ** 4)) / Z
    bound = resn / gap ** 2 if gap > 0 else float('inf')
    return dict(h=h, L=L, a=a, d=d, gap=gap, resn=resn, bound=bound, R=R, cert=R * bound * (1 + 1e-6),
                cmp_ok=cmp_ok, m2=m2 / h, m4=m4 / h / h)
print("%11s %9s %7s %9s %12s %10s %8s %10s %6s %7s %7s" % ("h", "L", "a", "d", "gap", "rho-bound", "R", "cert_mse", "cmp", "Et2/h", "Et4/h2"))
hs = [64000, 128000, 256000, 300000, 400000, 512000, 10**6, 2 * 10**6, 4 * 10**6, 10**7, 3 * 10**7, 10**8]
first_below = {}
for h in hs:
    r = row(h)
    print("%11d %9d %7d %9d %12d %10.3e %8.4f %10.3e %6s %7.3f %7.3f" %
          (h, r['L'], r['a'], r['d'], r['gap'], r['bound'], r['R'], r['cert'], r['cmp_ok'], r['m2'], r['m4']), flush=True)
    for thr in (1.0, 0.1, 0.01, 0.004):
        if r['cert'] < thr and thr not in first_below:
            first_below[thr] = h
print("first listed h with certified mse_bin below threshold:", first_below)
print("h * cert at the largest h:", hs[-1] * row(hs[-1])['cert'])
