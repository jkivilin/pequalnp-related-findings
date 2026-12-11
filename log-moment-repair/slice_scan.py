"""Float scan for the slice family: Z = {x : at most j ones among the r pattern coordinates},
n_f = k - r free coordinates. Gauge (least sup norm) of one top-slice column on Z, by the orbit LP."""
import math, sys, numpy as np
from math import comb
from scipy.optimize import linprog
def orbit_lp(k, r, j, t):
    nf = k - r
    var = [(a, b, w) for a in range(j + 1) for b in range(min(j - a, r - j) + 1) for w in range(nf + 1)]
    eqs = [(s, ta, ph) for s in range(j + 1) for ta in range(min(j - s, r - j) + 1) for ph in range(min(t - s - ta, nf) + 1) if s + ta + ph <= t]
    M = np.array([[comb(j - s, a - s) * comb(r - j - ta, b - ta) * comb(nf - ph, w - ph) if a >= s and b >= ta and w >= ph else 0
                   for (a, b, w) in var] for (s, ta, ph) in eqs], dtype=float)
    rhs = np.array([1.0 if ta == 0 and ph == 0 else 0.0 for (s, ta, ph) in eqs])
    nv = len(var)
    c = np.zeros(nv + 1); c[-1] = 1
    A_ub = np.vstack([np.hstack([np.eye(nv), -np.ones((nv, 1))]), np.hstack([-np.eye(nv), -np.ones((nv, 1))])])
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(2 * nv), A_eq=np.hstack([M, np.zeros((len(eqs), 1))]), b_eq=rhs,
                  bounds=[(None, None)] * nv + [(0, None)], method='highs')
    return res.fun if res.status == 0 else None
if __name__ == '__main__':
    for k in [int(a) for a in sys.argv[1:]]:
        t = math.ceil(math.log2(k)); j = t - 1
        eb = 2.0 ** (-math.ceil(k / 8) - math.ceil(k / 4))
        best = None
        for r in range(j + 1, k - t - 2):
            g = orbit_lp(k, r, j, t)
            if g is None: continue
            nf = k - r
            cap = min(comb(r, j), 2 ** (nf - 2))      # slices available, and room for disjoint cubes
            q = min(int(eb / g), cap)
            cand = (3 * q, r, g, q, comb(r, j))
            if best is None or cand > best: best = cand
        lo, r, g, q, cr = best
        print(f'k={k} t={t} j={j} eps*beta={eb:.3e} best r={r}: gauge(col)={g:.3e} q={q} (C(r,j)={cr}) certified min >= {lo}, <= {q*(2**(t+1)-1)}; budget={2**k//4096}; single undo={2**(t+1)-1}', flush=True)
