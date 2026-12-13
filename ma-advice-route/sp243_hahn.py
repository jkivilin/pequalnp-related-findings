# Side project 243, post 20353597: Hahn projection of g(t) = (-1)^C(h/2+t,2) on [-L,L].
# Part E (exact rationals): h = 50..400 (step 2) plus a few larger h.
# Part F (float64, symmetric tridiagonal eigenvectors of the Hahn operator K): large h,
#   cross-checked against Part E where both run.
# Self-contained; usage: python3 -I sp243_hahn.py [exact|float|all] [max float h, default 128000] [lapack driver] [min float h]
import sys, math, time
from fractions import Fraction as Fr
from math import comb

P_, DL_, AL_ = Fr(998, 10000), Fr(7085, 100000), Fr(17, 10000)
def params(h):
    return math.floor(DL_ * h), math.floor(AL_ * h), math.floor(P_ * h)  # L, a, d
def gsign(h, t):
    w = h // 2 + t
    return -1 if (w * (w - 1) // 2) % 2 else 1
FAIL = []
def check(name, cond):
    if not cond:
        FAIL.append(name); print("FAIL", name, flush=True)

def stieltjes_project(ts, wts, gv, deg, want_eig=None):
    """exact monic orthogonal polynomials for weights wts on points ts; returns the
    projection of gv onto degree <= deg, and optionally checks K p_j = lam_j p_j."""
    n = len(ts)
    pprev = None; pcur = [Fr(1)] * n
    P = [Fr(0)] * n
    norms = []
    for j in range(min(deg, n - 1) + 1):
        nj = sum(w * v * v for w, v in zip(wts, pcur))
        norms.append(nj)
        cj = sum(w * g * v for w, g, v in zip(wts, gv, pcur)) / nj
        P = [x + cj * v for x, v in zip(P, pcur)]
        if want_eig is not None:
            Kfun, lamj = want_eig
            Kp = Kfun(pcur)
            check("K p_%d = lambda_%d p_%d" % (j, j, j), all(x == lamj(j) * v for x, v in zip(Kp, pcur)))
        if j == min(deg, n - 1):
            break
        bj = sum(w * t * v * v for w, t, v in zip(wts, ts, pcur)) / nj
        nxt = [(t - bj) * v for t, v in zip(ts, pcur)]
        if pprev is not None:
            c = nj / norms[-2]
            nxt = [x - c * u for x, u in zip(nxt, pprev)]
        pprev, pcur = pcur, nxt
    return P

def exact_row(h, eig_check=False):
    L, a, d = params(h)
    ts = list(range(-L, L + 1))
    A = lambda t: (L - t) * (L + t + a + 1)
    rho = [comb(L + t + a, a) * comb(L - t + a, a) for t in ts]
    g = [gsign(h, t) for t in ts]
    lam = 2 * L * (L + a + 1)
    # identities
    check("g(t+1)+g(t-1)=0 h=%d" % h, all(gsign(h, t + 1) + gsign(h, t - 1) == 0 for t in ts))
    check("rho(t)A(t)=rho(t+1)A(-t-1) h=%d" % h, all(rho[i] * A(t) == rho[i + 1] * A(-t - 1) for i, t in enumerate(ts[:-1])))
    def Kf(f):
        out = []
        for i, t in enumerate(ts):
            v = 0
            if t < L: v += A(t) * (f[i] - f[i + 1])
            if t > -L: v += A(-t) * (f[i] - f[i - 1])
            out.append(v)
        return out
    Kg = Kf(g)
    res = [Kg[i] - lam * g[i] for i in range(len(ts))]
    check("(K-lam)g = -2t^2 g(t) + 2(a+1) t g(t+1) h=%d" % h,
          all(res[i] == -2 * t * t * g[i] + 2 * (a + 1) * t * gsign(h, t + 1) for i, t in enumerate(ts)))
    check("|(K-lam)g| <= 2t^2+2(a+1)|t| h=%d" % h, all(abs(res[i]) <= 2 * t * t + 2 * (a + 1) * abs(t) for i, t in enumerate(ts)))
    if eig_check:  # full eigen-structure: K p_j = j(j+2a+1) p_j for every j <= 2L
        stieltjes_project([Fr(t) for t in ts], [Fr(r) for r in rho], [Fr(x) for x in g], len(ts) - 1,
                          (Kf, lambda j: j * (j + 2 * a + 1)))
    P = stieltjes_project([Fr(t) for t in ts], [Fr(r) for r in rho], [Fr(x) for x in g], d)
    S = sum(rho)
    mse_rho = sum(r * (x - y) ** 2 for r, x, y in zip(rho, g, P)) / S
    binw = [comb(h, h // 2 + t) for t in ts]
    mse_bin = sum(b * (x - y) ** 2 for b, x, y in zip(binw, g, P)) / Fr(2) ** h
    tail = 1 - Fr(sum(binw), 2 ** h)
    # optimal degree-d approximant for the binomial weights on the window
    Pb = stieltjes_project([Fr(t) for t in ts], [Fr(b) for b in binw], [Fr(x) for x in g], d)
    mse_opt = sum(b * (x - y) ** 2 for b, x, y in zip(binw, g, Pb)) / Fr(2) ** h
    gapmin = (d + 1) * (d + 2 * a + 2) - lam
    resn = sum(r * x * x for r, x in zip(rho, res)) / S
    bound = (Fr(resn) / gapmin ** 2) if gapmin > 0 else None
    cmp_ = max(Fr(b * rho[L], binw[L] * r) for b, r in zip(binw, rho))
    maxP = max(abs(y) for y in P)
    return dict(h=h, L=L, a=a, d=d, gap=gapmin, mse_rho=float(mse_rho), mse_bin=float(mse_bin),
                mse_opt=float(mse_opt), tail=float(tail), bound=(float(bound) if bound is not None else None),
                cmp=float(cmp_), log2maxP=math.log2(float(maxP)) if maxP > 0 else 0.0,
                Pvals=P)

DRIVER = 'auto'   # 'stemr' (MRRR) avoids dstein's O(N k^2) reorthogonalization at large h
def float_row(h):
    import numpy as np
    from scipy.linalg import eigh_tridiagonal
    L, a, d = params(h)
    t = np.arange(-L, L + 1, dtype=np.float64)
    A = lambda tt: (L - tt) * (L + tt + a + 1)
    diag = A(t) + A(-t)
    off = -np.sqrt(A(t[:-1]) * A(-t[:-1] - 1))
    n = len(t)
    lo_idx = d + 1
    CH = 4000   # eigenvectors per chunk (memory: n * CH doubles)
    ranges = [(s0, min(n - 1, s0 + CH - 1)) for s0 in range(lo_idx, n, CH)]
    # log rho, normalized
    lg = math.lgamma
    lr = np.array([lg(L + tt + a + 1) - lg(a + 1) - lg(L + tt + 1) + lg(L - tt + a + 1) - lg(a + 1) - lg(L - tt + 1)
                   for tt in range(-L, L + 1)])
    m = lr.max(); lrn = lr - (m + math.log(np.exp(lr - m).sum()))
    sq = np.exp(lrn / 2)
    g = np.array([gsign(h, tt) for tt in range(-L, L + 1)], dtype=np.float64)
    r = np.zeros(n); mse_rho = 0.0; ev_err = 0.0
    for s0, s1 in ranges:
        w, V = eigh_tridiagonal(diag, off, select='i', select_range=(s0, s1), lapack_driver=DRIVER)
        j = np.arange(s0, s1 + 1, dtype=np.float64)
        ev_err = max(ev_err, float(np.max(np.abs(w - j * (j + 2 * a + 1)) / (j * (j + 2 * a + 1)))))
        coef = V.T @ (sq * g)
        r += V @ coef                # sqrt(rho~) (g - P), accumulated over chunks
        mse_rho += float(coef @ coef)
        del V
    lb = np.array([lg(h + 1) - lg(h // 2 + tt + 1) - lg(h // 2 - tt + 1) - h * math.log(2) for tt in range(-L, L + 1)])
    ratio = np.exp(lb - lrn)         # bin / rho~
    mse_bin = float(np.sum(ratio * r * r))
    # per-block e = E[g T], s = E[T^2] (T = P on the window, g on the tails) and the 69-block MSE
    tailp = 2.0 * sum(math.exp(lg(h + 1) - lg(h // 2 + tt + 1) - lg(h // 2 - tt + 1) - h * math.log(2)) for tt in range(L + 1, h // 2 + 1))
    binw = np.exp(lb)
    e_blk = tailp + float(np.sum(binw)) - float(np.sum(np.sqrt(binw * ratio) * g * r))
    s_blk = tailp + float(np.sum(binw)) - 2 * float(np.sum(np.sqrt(binw * ratio) * g * r)) + mse_bin
    mse69 = 1 - 2 * e_blk ** 69 + s_blk ** 69
    # crude floating error margin: |dr| <= 1e-12 per entry => |d mse| <= max(ratio)*(2|r|*eps*sqrt(n)+n eps^2)
    eps = 1e-12
    margin = float(ratio.max() * (2 * math.sqrt(float(r @ r)) * eps * math.sqrt(n) + n * eps * eps))
    ltail = [lg(h + 1) - lg(h // 2 + tt + 1) - lg(h // 2 - tt + 1) - h * math.log(2) for tt in range(L + 1, h // 2 + 1)]
    mt = max(ltail); log2tail = (mt + math.log(2 * sum(math.exp(x - mt) for x in ltail))) / math.log(2)
    tail = log2tail / h   # reported as log2(tail density)/h; compare -D = -0.01453
    lam = 2 * L * (L + a + 1)
    gapmin = (d + 1) * (d + 2 * a + 2) - lam
    gp1 = np.array([gsign(h, tt + 1) for tt in range(-L, L + 1)], dtype=np.float64)
    res = -2 * t * t * g + 2 * (a + 1) * t * gp1
    resn = float(np.sum(np.exp(lrn) * res * res))
    m2 = float(np.sum(np.exp(lrn) * t ** 2)); m4 = float(np.sum(np.exp(lrn) * t ** 4))
    bound = resn / gapmin ** 2 if gapmin > 0 else float('nan')
    cmp_ = float(np.max(np.exp((lb - lb[L]) - (lrn - lrn[L]))))
    return dict(h=h, L=L, a=a, d=d, gap=gapmin, mse_rho=mse_rho, mse_bin=mse_bin, margin=margin,
                tail=tail, bound=bound, cmp=cmp_, ev_err=ev_err, m2h=m2 / h, m4h2=m4 / h / h, mse69=mse69,
                ratio_max=float(ratio.max()), P_center=None)

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if mode in ('exact', 'all'):
        print("== exact (rational) Hahn projection; MSE in binomial weights on the window ==")
        print("%5s %4s %3s %3s %7s %10s %10s %10s %10s %10s %8s" %
              ("h", "L", "a", "d", "gap", "mse_rho", "mse_bin", "mse_opt", "tail", "spec_bnd", "cmp"))
        hs = list(range(50, 401, 2)) + [500, 600, 800, 1000]
        rows = {}
        t0 = time.time()
        for h in hs:
            R = exact_row(h, eig_check=(h <= 200 or h % 50 == 0 and h <= 400))
            rows[h] = R
            if h % 10 == 0 or h > 400:
                print("%5d %4d %3d %3d %7d %10.3e %10.3e %10.3e %10.3e %10s %8.3g" %
                      (h, R['L'], R['a'], R['d'], R['gap'], R['mse_rho'], R['mse_bin'], R['mse_opt'], R['tail'],
                       ("%.2e" % R['bound']) if R['bound'] is not None else "gap<=0", R['cmp']), flush=True)
        mb = [rows[h]['mse_bin'] for h in range(50, 401, 2)]
        print("exact h=50..400: max mse_bin %.4g (h=%d), min %.4g (h=%d); time %.0fs" %
              (max(mb), 50 + 2 * mb.index(max(mb)), min(mb), 50 + 2 * mb.index(min(mb)), time.time() - t0))
        print("number of h in 50..400 with mse_bin < 0.01: %d of %d" % (sum(x < 0.01 for x in mb), len(mb)))
        globals()['EXACT_ROWS'] = rows
    if mode in ('float', 'all'):
        print("== float64 Hahn eigenvectors (complement j > d) ==")
        print("%7s %5s %4s %5s %9s %10s %10s %9s %10s %10s %7s %7s %8s %8s %8s" %
              ("h", "L", "a", "d", "gap", "mse_rho", "mse_bin", "margin", "lg2tail/h", "spec_bnd", "cmp", "Et2/h", "Et4/h2", "ev_err", "mse69"))
        maxh = int(sys.argv[2]) if len(sys.argv) > 2 else 128000
        minh = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        global DRIVER
        DRIVER = sys.argv[3] if len(sys.argv) > 3 else 'auto'
        hs = [h for h in [400, 600, 800, 1000, 2000, 4000, 8000, 16000, 32000, 64000, 128000, 256000, 512000] if minh <= h <= maxh]
        for h in hs:
            t0 = time.time()
            R = float_row(h)
            print("%7d %5d %4d %5d %9d %10.3e %10.3e %9.1e %10.3e %10.3e %7.3g %7.3g %8.3g %8.1e %8.4f  (%.0fs)" %
                  (h, R['L'], R['a'], R['d'], R['gap'], R['mse_rho'], R['mse_bin'], R['margin'], R['tail'], R['bound'],
                   R['cmp'], R['m2h'], R['m4h2'], R['ev_err'], R['mse69'], time.time() - t0), flush=True)
            if 'EXACT_ROWS' in globals() and h in EXACT_ROWS:
                E = EXACT_ROWS[h]
                agree = abs(E['mse_bin'] - R['mse_bin']) <= 1e-9 + 1e-6 * E['mse_bin']
                check("float vs exact mse_bin h=%d" % h, agree)
                print("   cross-check vs exact: %.10g vs %.10g  %s" % (R['mse_bin'], E['mse_bin'], "ok" if agree else "MISMATCH"))
    print("ALL PASS" if not FAIL else "FAILURES: %d" % len(FAIL))
    sys.exit(0 if not FAIL else 1)

if __name__ == '__main__':
    main()
