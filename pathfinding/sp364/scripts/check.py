# Independent check of the numeric hypotheses of SP364.gb_chain_F2 (GUEChain.lean),
# transcribed from the Lean definitions of DelocNum, GbNum, delocBound, normFail, topFail.
import sys
from mpmath import mp, mpf, log, exp, sin, pi, sqrt, ceil, floor, nstr
mp.dps = 400

def topFail(b):
    nf = normFail(b)
    return nf + 4 * exp(-b / 20000) + 2 * (exp(b / 10) * mpf('0.9') ** (b - 2))

def normFail(b):
    return 2 * exp(b * log(121) - (mpf(92) / 25) ** 2 * b / 2)

def delocBound(b, r2, t1, t3):
    return exp(-2 * b * t1 ** 2) + b * exp(-r2 ** 2) + exp(-2 * b * t3 ** 2)

def DelocNum(b, L, mu, eps0, K, r1, r2, t1, t3):
    c = [0 < r1, 0 < r2, 0 <= t1, t1 < exp(-r1 ** 2), 0 <= t3, 0 <= eps0,
         4 * L * r2 ** 2 <= mu * (r1 ** 2 * (exp(-r1 ** 2) - t1) * b),
         (1 - exp(-(eps0 * r2) ** 2) + t3) * b <= K]
    return all(c), c

def GbNum(b, q, L, gap, mu, eps0, K, beta, h0, t0, dF):
    D_lhs = (K + (q * beta / pi + t0) * b + 2 * L
             + 2 * (b * ((2 / gap) * (12 * mu)) / (eps0 ** 2 * sin(beta / 2) ** 2)))
    D_rhs = b / 20 - L
    lnN = log(1 + 2 * b ** 2 * (q - 1))
    ex = -(h0 * sin(q * beta / 2)) ** 2 / ((1 + 2 * mpf(q)) ** 2 * ((24 / gap + 8) * mu))
    P = (1 - exp(-h0 ** 2)) + exp(L * lnN + ex) + exp(-2 * b * t0 ** 2)
    c = [0 < gap, gap <= 1, 0 < mu, 0 < eps0, 0 < beta, beta <= pi / q, 0 < h0, 0 <= t0,
         D_lhs <= D_rhs, P <= dF]
    return all(c), c, (D_lhs / b, D_rhs / b, P)

def params(k, q, L, dG, r1s=mpf(1), t1=None, t3=None, ep2r2=mpf(1) / 400, r2fac=mpf(1000),
           beta=None, h0s=None):
    b = mpf(10) ** k
    gap = b ** (mpf(-3) / 4)
    if t1 is None: t1 = b ** (mpf(-1) / 3)        # exp(-2 b t1^2) negligible
    if t3 is None: t3 = b ** (mpf(-1) / 3)
    r1 = sqrt(r1s)
    r2 = sqrt(log(r2fac * b))                     # b e^{-r2^2} = 1/r2fac
    mu = 4 * L * r2 ** 2 / (r1 ** 2 * (exp(-r1 ** 2) - t1) * b) * (1 + mpf(10) ** -150)
    eps0 = sqrt(ep2r2) / r2
    K = int(ceil((1 - exp(-(eps0 * r2) ** 2) + t3) * b))
    t0 = b ** (mpf(-1) / 3)
    dB = delocBound(b, r2, t1, t3)
    tf, nf = topFail(b), normFail(b)
    dF = mpf(1) / 2 - tf - nf - dG - dB
    return dict(b=b, gap=gap, t1=t1, t3=t3, r1=r1, r2=r2, mu=mu, eps0=eps0, K=K, t0=t0,
                dB=dB, tf=tf, nf=nf, dF=dF)

def feasible(k, q, L, dG, **kw):
    P = params(k, q, L, dG, **kw)
    ok1, _ = DelocNum(P['b'], L, P['mu'], P['eps0'], P['K'], P['r1'], P['r2'], P['t1'], P['t3'])
    if not ok1 or P['dF'] < 0:
        return None
    # scan beta (via f = q beta / pi) and h0^2
    for f in [mpf(x) / 10000 for x in (5, 10, 20, 30, 50, 80, 100, 150, 200, 250, 300, 350, 400)]:
        beta = f * pi / q
        for frac in (mpf(1) / 4, mpf(1) / 2, mpf(3) / 4, mpf(9) / 10):
            h0 = sqrt(-log(1 - frac * P['dF']))
            ok, c, info = GbNum(P['b'], q, L, P['gap'], P['mu'], P['eps0'], P['K'], beta, h0,
                                P['t0'], P['dF'])
            if ok:
                budget = P['tf'] + P['nf'] + dG + P['dB'] + P['dF']
                assert budget <= mpf(1) / 2
                return dict(P, beta=beta, h0=h0, f=f, info=info, budget=budget)
    return None

def maxL(k, q, dG, **kw):
    lo, L = 0, 1
    while feasible(k, q, L, dG, **kw):
        lo = L; L *= 2
    hi = L
    while hi - lo > max(1, lo // 2000):
        mid = (lo + hi) // 2
        if feasible(k, q, mid, dG, **kw): lo = mid
        else: hi = mid
    return lo

def trivial_threshold(k, q, d=1):
    # min over p (prime, p not | q) and S >= b^2 (every vertex of the b^2-vertex Tseitin
    # formula must contribute an initial line; init lines have size >= 2) of the RHS.
    b = mpf(10) ** k
    S = b ** 2
    best = None
    for p in (2, 3, 5, 7):
        if q % p == 0: continue
        v = 100 * (p + 1) * ((p - 1) * int(ceil(4 * log(4 * S + 4)))) ** d
        best = v if best is None else min(best, v)
    return best

if __name__ == '__main__':
    dG = mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf('0.2')
    for q in (2, 3):
        for k in [int(x) for x in (sys.argv[2:] or ['60', '70', '80', '90', '100', '110', '120', '130'])]:
            m = maxL(k, q, dG)
            T1 = trivial_threshold(k, q, 1)
            T2 = trivial_threshold(k, q, 2)
            print(f'q={q} b=10^{k}: max L = {m}   RHS floor (S>=b^2): d=1 {T1}, d=2 {T2}', flush=True)
