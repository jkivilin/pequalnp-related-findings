"""Fixtures for the slice family (see replay_slice.py for the definitions).
scipy is used for a float LP only; the witness written is solved and checked exactly."""
import json, math, sys, itertools
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.optimize import linprog

def orbit_system(k, r, j, t):
    nf = k - r
    var = [(a, b, w) for a in range(j + 1) for b in range(min(j - a, r - j) + 1) for w in range(nf + 1)]
    eqs = [(s, ta, ph) for s in range(j + 1) for ta in range(min(j - s, r - j) + 1) for ph in range(min(t - s - ta, nf) + 1)]
    co = lambda e, v: (comb(j - e[0], v[0] - e[0]) * comb(r - j - e[1], v[1] - e[1]) * comb(nf - e[2], v[2] - e[2])
                       if v[0] >= e[0] and v[1] >= e[1] and v[2] >= e[2] else 0)
    size = lambda v: comb(j, v[0]) * comb(r - j, v[1]) * comb(nf, v[2])
    return var, eqs, co, size

def float_lp(k, r, j, t):
    """scaled variables x_v = u_v * size(v) / total, objective g' = g * total... returns u (float) and g"""
    var, eqs, co, size = orbit_system(k, r, j, t)
    sz = np.array([float(size(v)) for v in var]); tot = sz.sum()
    # x_v = u_v * sz_v ; |x_v| <= G * sz_v / tot  with G = g * tot
    M = np.array([[co(e, v) / size(v) for v in var] for e in eqs], dtype=float)
    rhs = np.array([1.0 if e[1] == 0 and e[2] == 0 else 0.0 for e in eqs])
    nv = len(var); w = sz / tot
    # x = xp - xm with xp, xm >= 0 and xp + xm <= w G
    c = np.zeros(2 * nv + 1); c[-1] = 1
    A_ub = np.hstack([np.eye(nv), np.eye(nv), -w[:, None]])
    A_eq = np.hstack([M, -M, np.zeros((len(eqs), 1))])
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(nv), A_eq=A_eq, b_eq=rhs, bounds=[(0, None)] * (2 * nv + 1), method='highs')
    assert res.status == 0
    x = res.x[:nv] - res.x[nv:2 * nv]; G = res.x[-1]
    return x / sz, G / tot

def exact_witness(k, r, j, t, uf, gf):
    """exact vertex from the float solution: variables at the bound are set to +-gamma, and gamma and the
    interior variables are solved exactly (interior variables left free by the elimination keep their
    rounded float values)."""
    var, eqs, co, size = orbit_system(k, r, j, t)
    nv = len(var)
    act = [i for i in range(nv) if abs(uf[i]) >= gf * (1 - 1e-6)]
    sg = {i: (1 if uf[i] > 0 else -1) for i in act}
    zero = {i for i in range(nv) if abs(uf[i]) <= gf * 1e-9}
    inter = sorted((i for i in range(nv) if i not in sg and i not in zero), key=lambda i: -abs(uf[i]))
    cols = ['g'] + inter
    rows = []
    for e in eqs:
        row = [Fr(sum(sg[i] * co(e, var[i]) for i in act))] + [Fr(co(e, var[i])) for i in inter]
        rows.append(row + [Fr(1 if e[1] == 0 and e[2] == 0 else 0)])
    nc = len(cols); piv = []; rr = 0
    for c in range(nc):
        p = next((q for q in range(rr, len(rows)) if rows[q][c] != 0), None)
        if p is None: continue
        rows[rr], rows[p] = rows[p], rows[rr]
        inv = 1 / rows[rr][c]; rows[rr] = [v * inv for v in rows[rr]]
        for q in range(len(rows)):
            if q != rr and rows[q][c] != 0:
                f = rows[q][c]; rows[q] = [x - f * y for x, y in zip(rows[q], rows[rr])]
        piv.append((rr, c)); rr += 1
        if rr == len(rows): break
    for q in range(rr, len(rows)):
        assert all(v == 0 for v in rows[q]), 'inconsistent system'
    pc = {c for _, c in piv}
    assert 0 in pc
    val = [None] * nc
    for c in range(nc):
        if c not in pc: val[c] = Fr(float(uf[cols[c]])).limit_denominator(10 ** 40) if uf[cols[c]] != 0 else Fr(0)
    for rrow, c in piv:
        val[c] = rows[rrow][nc] - sum(rows[rrow][x] * val[x] for x in range(nc) if x not in pc and rows[rrow][x] != 0)
    gam = val[0]
    u = [None] * nv
    for i in act: u[i] = sg[i] * gam
    for c in range(1, nc): u[cols[c]] = val[c]
    for i in zero: u[i] = Fr(0)
    for e in eqs:
        assert sum(co(e, var[i]) * u[i] for i in range(nv)) == (1 if e[1] == 0 and e[2] == 0 else 0)
    return var, u

def fixture(k, r, q=None):
    t = math.ceil(math.log2(k)); j = t - 1; nf = k - r
    beta = Fr(1, 2 ** math.ceil(k / 8)); eps = Fr(1, 2 ** math.ceil(k / 4)); eb = eps * beta
    uf, gf = float_lp(k, r, j, t)
    var, u = exact_witness(k, r, j, t, uf, gf)
    gam = max(abs(v) for v in u)
    cap = min(comb(r, j), 2 ** (nf - 2))
    qmax = min(int(eb / gam), cap)
    if q is None: q = max(qmax, 1)
    pats = list(itertools.combinations(range(r), j))[:q]
    return {
        'name': f'slice-k{k}-r{r}-q{q}', 'k': k, 't': t, 'r': r, 'j': j, 'n_free': nf, 'q': q,
        'beta': str(beta), 'eps': str(eps), 'eps_beta': str(eb), 'budget': 2 ** k // 4096,
        'Z': 'x in {0,1}^k with at most j ones among coordinates 0..r-1 (zero set of the sum of all products of j+1 of them)',
        'b0': 'parity of all k coordinates',
        'patterns': [list(J) for J in pats],
        'u0_orbit': {f'{a},{b},{w}': str(v) for (a, b, w), v in zip(var, u)},
        'u0_max': str(gam), 'gauge_hypothesis_holds': q * gam <= eb, 'slack_hypothesis_holds': q * gam <= Fr(1, 2) - beta,
        'lower_bound': q * (2 ** (t - j + 1) - 1), 'upper_bound': q * (2 ** (t + 1) - 1),
    }

if __name__ == '__main__':
    for spec in sys.argv[1:]:
        parts = [int(v) for v in spec.split(',')]
        fx = fixture(*parts)
        json.dump(fx, open(f'fixtures/{fx["name"]}.json', 'w'), indent=1)
        print(fx['name'], 'u0_max', float(Fr(fx['u0_max'])), 'q', fx['q'], 'gauge', fx['gauge_hypothesis_holds'], 'bounds', fx['lower_bound'], fx['upper_bound'], flush=True)
