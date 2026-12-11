#!/usr/bin/env python3
"""Replay the parity fixtures with exact rational arithmetic (standard library only).

usage: replay.py FIXTURE.json [...] [--brute KMAX]

For each fixture (domain Z = the face {x_k = 0} or the full cube, b0 = parity of the free
coordinates, x* = 0...0, d = +A_x* or -A_x*) it checks, exactly:
  1. the parameters t, beta, eps and the budget floor(2^k/4096), from the ambient k;
  2. A_Z u = d and |u_x| <= eps*beta, with u constant on the Hamming layers around x*
     (if the fixture says the gauge hypothesis fails, it checks the dual obstruction instead);
  3. A_Z p = b and beta <= p_x <= 1-beta, where b is the moment vector of b0 plus d;
  4. the Boolean witness: b0 with the addresses of T flipped has moment vector b
     (so b is in A_Z{0,1}^Z), i.e. d = sum_{x in T} (1 - 2 b0(x)) A_x, T distinct addresses in Z;
  5. the dual polynomial, which shows that max|u_x| in the fixture is the least possible.
Layer form of the moment equations: for a monomial x^S on i free coordinates and a table
that is c_j on the layer {x : |x| = j}, sum_x c_|x| x^S = sum_j C(n-i, j-i) c_j. Monomials that
contain x_k vanish on the face on both sides. With --brute KMAX the same identities are also
checked point by point over all of Z and all monomials, for fixtures with k <= KMAX.
"""
import itertools, json, math, sys
from fractions import Fraction as Fr
from math import comb

def check(fx, brute):
    k = fx['k']; face = fx['domain'] == 'face'; n = k - 1 if face else k
    assert fx['n_free'] == n
    t = math.ceil(math.log2(k)); beta = Fr(1, 2 ** math.ceil(k / 8)); eps = Fr(1, 2 ** math.ceil(k / 4))
    assert fx['t'] == t and Fr(fx['beta']) == beta and Fr(fx['eps']) == eps and Fr(fx['eps_beta']) == eps * beta
    budget = 2 ** k // 4096
    assert fx['budget'] == budget
    assert t < n, 'parity has the moments of the constant 1/2 only below degree n'
    sign = fx['sign']; assert sign in (1, -1)
    xs = fx['x_star']; assert xs == [0] * n
    u = [Fr(v) for v in fx['u_layers']]; p = [Fr(v) for v in fx['p_layers']]
    assert len(u) == n + 1 and len(p) == n + 1
    coef = lambda i, j: comb(n - i, j - i) if j >= i else 0
    # 2. A_Z u = d  (d_S = sign * [S empty], because x* = 0)
    for i in range(t + 1):
        assert sum(coef(i, j) * u[j] for j in range(n + 1)) == (sign if i == 0 else 0)
    gamma = max(abs(v) for v in u)
    assert gamma == Fr(fx['gauge_of_column_exact'])
    # 5. dual polynomial g(j) = prod (r - j): for every table u' with A_Z u' = d,
    #    g(0) = |sum_x u'_x g(|x|)| <= max|u'| * sum_j C(n,j)|g(j)|   (g(|x|) has degree <= t in x)
    roots = [Fr(r) for r in fx['dual_roots']]; assert len(roots) <= t
    g = [math.prod(r - j for r in roots) for j in range(n + 1)]
    lower = abs(g[0]) / sum(comb(n, j) * abs(g[j]) for j in range(n + 1))
    assert lower == gamma, 'the fixture u is not optimal'
    gauge_ok = gamma <= eps * beta
    assert gauge_ok == fx['gauge_hypothesis_holds']
    # 3. A_Z p = b : b_S = #{x >= S, |x| odd} + sign*[S empty] = 2^(n-i-1) + sign*[i = 0]
    for i in range(t + 1):
        assert sum(coef(i, j) * p[j] for j in range(n + 1)) == 2 ** (n - i - 1) + (sign if i == 0 else 0)
    slack_ok = all(beta <= v <= 1 - beta for v in p)
    assert slack_ok == fx['slack_hypothesis_holds']
    # 4. the Boolean witness: sum_{x in T} (1 - 2 b0(x)) x^S = d_S for all S with |S| <= t
    T = [tuple(x) for x in fx['T']]
    assert len(set(T)) == len(T) and all(len(x) == n and set(x) <= {0, 1} for x in T)
    for i in range(t + 1):
        for S in itertools.combinations(range(n), i):
            tot = sum((1 - 2 * (sum(x) % 2)) for x in T if all(x[c] for c in S))
            assert tot == (sign if i == 0 else 0)
    assert fx['min_flips'] == len(T)
    assert fx['within_budget'] == (len(T) <= budget)
    if sign == 1:
        assert len(T) == 1          # d != 0, so one flip is the minimum
    else:
        assert len(T) == 2 ** (t + 1) - 1   # the lower bound is the theorem quoted in the fixture
    did_brute = False
    if brute is not None and k <= brute:
        pts = list(itertools.product((0, 1), repeat=n))
        for i in range(t + 1):
            for S in itertools.combinations(range(n), i):
                sup = [x for x in pts if all(x[c] for c in S)]
                d_S = sign if i == 0 else 0
                assert sum(u[sum(x)] for x in sup) == d_S
                b_S = sum(sum(x) % 2 for x in sup) + d_S
                assert sum(p[sum(x)] for x in sup) == b_S
        did_brute = True
    return dict(name=fx['name'], k=k, t=t, eps_beta=eps * beta, gauge=gamma, gauge_ok=gauge_ok, slack_ok=slack_ok,
                budget=budget, flips=len(T), brute=did_brute)

if __name__ == '__main__':
    args = sys.argv[1:]; brute = None
    if '--brute' in args:
        i = args.index('--brute'); brute = int(args[i + 1]); del args[i:i + 2]
    print('fixture | eps*beta | exact gauge of d | gauge hyp | slack hyp | budget | min flips | verdict')
    for fn in args:
        r = check(json.load(open(fn)), brute)
        hyp = r['gauge_ok'] and r['slack_ok']
        verdict = ('hypotheses fail' if not hyp else
                   ('within budget' if r['flips'] <= r['budget'] else 'HYPOTHESES HOLD, FLIPS EXCEED BUDGET'))
        print(f"{r['name']} | {r['eps_beta']} | {r['gauge']} ~ {float(r['gauge']):.3e} | {r['gauge_ok']} | {r['slack_ok']} | "
              f"{r['budget']} | {r['flips']} | {verdict}{' | point-by-point check done' if r['brute'] else ''}")
