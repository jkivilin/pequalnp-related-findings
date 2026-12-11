"""Build the parity fixtures. Float LP (scipy) is used only to guess the interior layers B;
everything written to the fixture is recomputed and checked exactly with fractions."""
import json, math, sys
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.optimize import linprog

def guess(n, t):
    """float LP: interior layers B and the signs of the layers at the bound"""
    M = np.array([[comb(n - i, j - i) if j >= i else 0 for j in range(n + 1)] for i in range(t + 1)], dtype=float)
    rhs = np.zeros(t + 1); rhs[0] = 1
    c = np.zeros(n + 2); c[-1] = 1
    A_ub = np.vstack([np.hstack([np.eye(n + 1), -np.ones((n + 1, 1))]), np.hstack([-np.eye(n + 1), -np.ones((n + 1, 1))])])
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(2 * n + 2), A_eq=np.hstack([M, np.zeros((t + 1, 1))]), b_eq=rhs,
                  bounds=[(None, None)] * (n + 1) + [(0, None)], method='highs-ds')
    u = res.x[:-1]; g = res.x[-1]
    B = sorted(j for j in range(n + 1) if abs(u[j]) < g * (1 - 1e-7))
    sgn = [0 if j in B else (1 if u[j] > 0 else -1) for j in range(n + 1)]
    return B, sgn

def solve_any(rows, rhs):
    """exact Gaussian elimination for a consistent system with independent columns"""
    R = len(rows); N = len(rows[0]); a = [list(map(Fr, r)) + [Fr(b)] for r, b in zip(rows, rhs)]
    piv = 0
    for c in range(N):
        p = next(r for r in range(piv, R) if a[r][c] != 0)
        a[piv], a[p] = a[p], a[piv]
        inv = 1 / a[piv][c]; a[piv] = [v * inv for v in a[piv]]
        for r in range(R):
            if r != piv and a[r][c] != 0:
                f = a[r][c]; a[r] = [v - f * w for v, w in zip(a[r], a[piv])]
        piv += 1
    assert all(all(v == 0 for v in a[r]) for r in range(piv, R)), 'inconsistent'
    return [a[r][N] for r in range(N)]

def layer_solution(n, t, B, sgn):
    """exact optimum of min max|u_j| s.t. sum_j C(n-i,j-i) u_j = [i=0] (i=0..t).
    Returns gamma, u and the roots of a dual polynomial g of degree <= t with
    g(0) / sum_j C(n,j)|g(j)| = gamma."""
    coef = lambda i, j: comb(n - i, j - i) if j >= i else 0
    # unknowns: gamma, then u_b for b in B
    rows = [[sum(sgn[j] * coef(i, j) for j in range(n + 1))] + [coef(i, b) for b in B] for i in range(t + 1)]
    sol = solve_any(rows, [1 if i == 0 else 0 for i in range(t + 1)])
    gamma = sol[0]
    u = [gamma * sgn[j] for j in range(n + 1)]
    for b, v in zip(B, sol[1:]): u[b] = v
    for i in range(t + 1):
        assert sum(coef(i, j) * u[j] for j in range(n + 1)) == (1 if i == 0 else 0)
    assert gamma > 0 and all(abs(v) <= gamma for v in u), 'guess is not optimal'
    # dual polynomial: roots at B and at half-integers where the sign changes with no interior layer between
    roots = [Fr(b) for b in B]
    prev = None; seenB = False
    for j in range(n + 1):
        if sgn[j] == 0: seenB = True; continue
        if prev is not None and sgn[j] != sgn[prev] and not seenB:
            roots.append(Fr(2 * j - 1, 2))
        prev = j; seenB = False
    assert len(roots) <= t
    g = [math.prod(r - j for r in roots) for j in range(n + 1)]
    dual = g[0] / sum(comb(n, j) * abs(g[j]) for j in range(n + 1))
    assert dual == gamma, (dual, gamma)
    return gamma, u, sorted(roots)

def fixture(k, domain, sign):
    n = k - 1 if domain == 'face' else k
    t = math.ceil(math.log2(k)); beta = Fr(1, 2 ** math.ceil(k / 8)); eps = Fr(1, 2 ** math.ceil(k / 4))
    B, sgn = guess(n, t)
    gamma, u0, roots = layer_solution(n, t, B, sgn)
    hyp_gauge = gamma <= eps * beta
    hyp_slack = gamma <= Fr(1, 2) - beta
    # x* = 0...0, b0 = parity (b0(x*) = 0, so flipping x* adds +A_x*). sign=+1: d = +A_x* ; sign=-1: d = -A_x*
    u = [sign * v for v in u0]
    p = [Fr(1, 2) + v for v in u]
    if sign == 1:
        T = [[0] * n]; minflips = 1
        why = 'T = {x*} realises d; d != 0 so at least one flip is needed.'
    else:
        T = [[(x >> i) & 1 for i in range(t + 1)] + [0] * (n - t - 1) for x in range(1, 2 ** (t + 1))]
        minflips = 2 ** (t + 1) - 1
        why = ('T = (the subcube on the first t+1 coordinates through x*) minus x*. Lower bound: if delta is any signed '
               'repair, delta + e_{x*} is a nonzero integer table (its value at x* is 1 or 2) whose moments of degree <= t '
               'vanish, so it is nonzero in at least 2^(t+1) points (Lean: SP94.undo_cost, from SP89.moment_support).')
    return {
        'name': f'parity-{"flip" if sign == 1 else "undo"}-{domain}-k{k}',
        'k': k, 'domain': domain, 'n_free': n, 't': t, 'beta': str(beta), 'eps': str(eps), 'eps_beta': str(eps * beta),
        'budget': 2 ** k // 4096, 'b0': 'parity of the free coordinates', 'x_star': [0] * n, 'sign': sign,
        'd': f'{"+" if sign == 1 else "-"}A_x*', 'dual_roots': [str(r) for r in roots], 'gauge_of_column_exact': str(gamma),
        'gauge_hypothesis_holds': hyp_gauge, 'slack_hypothesis_holds': hyp_slack,
        'u_layers': [str(v) for v in u], 'p_layers': [str(v) for v in p],
        'T': T, 'min_flips': minflips, 'min_flips_reason': why,
        'within_budget': minflips <= 2 ** k // 4096,
    }

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    rows = []
    for k in range(lo, hi + 1):
        for domain in ('face', 'full'):
            for sign in (1, -1):
                fx = fixture(k, domain, sign)
                json.dump(fx, open(f'fixtures/{fx["name"]}.json', 'w'), indent=1)
            rows.append((k, domain, fx['t'], fx['eps_beta'], float(Fr(fx['gauge_of_column_exact'])), fx['gauge_hypothesis_holds'],
                         fx['slack_hypothesis_holds'], fx['budget'], fx['min_flips']))
    for r in rows: print(*r)
