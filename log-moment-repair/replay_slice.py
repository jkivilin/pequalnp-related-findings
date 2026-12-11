#!/usr/bin/env python3
"""Replay the slice fixtures with exact rational arithmetic (standard library only).

usage: replay_slice.py FIXTURE.json [...] [--brute KMAX]

The family. Ambient width k, t = ceil(log2 k), j = t-1. Coordinates 0..r-1 are *pattern*
coordinates, the other n_f = k-r are *free*. The last two free coordinates are U; the free
coordinates before them hold an index.
  Z   = {x : at most j pattern coordinates are 1}  (zero set of the sum of all products of
        j+1 pattern coordinates, a nonzero multilinear polynomial of degree j+1 = t);
  b0  = parity of all coordinates, on Z;  s(x) = 1 - 2 b0(x);
  y_i = (pattern J_i, free part = binary index i, U part 0), for the q listed patterns J_i
        (sets of exactly j pattern coordinates);
  d   = - sum_i s(y_i) A_{y_i}      (every y_i is to be moved against its sign);
  C_i = the (t+1)-dimensional subcube through y_i that varies the coordinates J_i and U;
  T   = union of the C_i minus the y_i;   b1 = b0 with T flipped.
Checked exactly:
  1. parameters, and that the fixture is inside the family;
  2. the orbit table u0: the table u^(0)(x) = u0[#(a∩J_0), #(a∖J_0), |z|] (a = pattern of x,
     z = free part) satisfies sum_x u^(0)(x) g(x) = g(1_{J_0}, 0) for every monomial g of degree <= t,
     i.e. A_Z u^(0) = A_{y} for y = (J_0, 0). The same table moved by a permutation of the
     pattern coordinates and a translation of the free coordinates serves every y_i (these maps
     preserve Z and the polynomials of degree <= t). u = - sum_i s(y_i) u^(i), so A_Z u = d and
     |u_x| <= q * max|u0|;  the gauge hypothesis is checked as q * max|u0| <= eps*beta;
  3. p = 1/2 + u: A_Z b0 = A_Z (1/2) because n_f > t (the parity sign sums to zero over the free
     cube against any monomial of degree <= t), so A_Z p = b;  beta <= p <= 1-beta from |u| <= eps*beta;
  4. T: the C_i are subcubes of dimension t+1 inside Z (patterns below J_i have at most j ones),
     pairwise disjoint (the index coordinates are constant on a cube and differ between cubes),
     y_i in C_i; on a subcube the parity sign alternates, so sum_{x in C_i} s(x) x^S = 0 for
     |S| <= t; this identity is checked by direct summation for the first cube (for all cubes, and
     the whole of T against d, when the total is small; the cubes are listed point by point up to
     300000 points);
  5. the bounds: |T| = q (2^(t+1) - 1); the lower bound q (2^(t-j+1) - 1) is the theorem
     SP94.slice_cost (Lean), from the moment-support bound inside each slice {pattern = J_i}.
With --brute KMAX, for k <= KMAX everything is also checked point by point on Z.
"""
import itertools, json, math, sys
from fractions import Fraction as Fr
from math import comb

def check(fx, brute):
    k = fx['k']; r = fx['r']; q = fx['q']
    t = math.ceil(math.log2(k)); j = t - 1; nf = k - r
    beta = Fr(1, 2 ** math.ceil(k / 8)); eps = Fr(1, 2 ** math.ceil(k / 4)); eb = eps * beta
    assert (fx['t'], fx['j'], fx['n_free']) == (t, j, nf)
    assert Fr(fx['beta']) == beta and Fr(fx['eps']) == eps and Fr(fx['eps_beta']) == eb and fx['budget'] == 2 ** k // 4096
    assert j + 1 <= t and j <= r and nf > t and nf >= 2
    pats = [tuple(J) for J in fx['patterns']]
    assert len(pats) == q == len(set(pats)) and all(len(J) == j and len(set(J)) == j and set(J) <= set(range(r)) for J in pats)
    assert q <= 2 ** (nf - 2), 'the index must fit in the free coordinates before U'
    # 2. orbit identities
    u0 = {tuple(int(v) for v in key.split(',')): Fr(val) for key, val in fx['u0_orbit'].items()}
    var = [(a, b, w) for a in range(j + 1) for b in range(min(j - a, r - j) + 1) for w in range(nf + 1)]
    assert set(u0) == set(var)
    for s in range(j + 1):
        for ta in range(min(j - s, r - j) + 1):
            for ph in range(min(t - s - ta, nf) + 1):
                tot = sum(comb(j - s, a - s) * comb(r - j - ta, b - ta) * comb(nf - ph, w - ph) * u0[(a, b, w)]
                          for (a, b, w) in var if a >= s and b >= ta and w >= ph)
                assert tot == (1 if ta == 0 and ph == 0 else 0)
    gam = max(abs(v) for v in u0.values())
    assert gam == Fr(fx['u0_max'])
    gauge_ok = q * gam <= eb
    slack_ok = q * gam <= Fr(1, 2) - beta
    assert gauge_ok == fx['gauge_hypothesis_holds'] and slack_ok == fx['slack_hypothesis_holds']
    # 4. the flip set
    U = (k - 2, k - 1); idx = list(range(r, k - 2))
    def y_of(i):
        x = [0] * k
        for c in pats[i]: x[c] = 1
        for b, c in enumerate(idx): x[c] = (i >> b) & 1
        return tuple(x)
    def cube_of(i):
        y = y_of(i); vary = list(pats[i]) + list(U); out = []
        for bits in itertools.product((0, 1), repeat=len(vary)):
            x = list(y)
            for c, v in zip(vary, bits): x[c] = v
            out.append(tuple(x))
        return out
    sgn = lambda x: 1 - 2 * (sum(x) % 2)
    inZ = lambda x: sum(x[:r]) <= j
    # disjointness, structurally: cube i varies only J_i and U; the index coordinates (free, before U)
    # are constant on it and spell i, so different cubes differ in an index coordinate.
    assert set(idx).isdisjoint(set(range(r)) | set(U)) and len(idx) == nf - 2
    assert len({tuple(y_of(i)[c] for c in idx) for i in range(q)}) == q
    for i in range(q):
        y = y_of(i)
        assert sum(y[:r]) == j and y[U[0]] == 0 and y[U[1]] == 0          # y_i in the top slice, U part 0
    enumerate_all = q * 2 ** (t + 1) <= 300000
    T = []
    if enumerate_all:
        allpts = set()
        for i in range(q):
            C = cube_of(i); y = y_of(i)
            assert len(C) == 2 ** (t + 1) and y in C and all(inZ(x) for x in C)
            assert not (allpts & set(C)); allpts |= set(C)
            T += [x for x in C if x != y]
        assert len(T) == len(set(T)) == q * (2 ** (t + 1) - 1)
    else:
        C = cube_of(0)
        assert len(C) == 2 ** (t + 1) and y_of(0) in C and all(inZ(x) for x in C)
    assert fx['upper_bound'] == q * (2 ** (t + 1) - 1)
    assert fx['lower_bound'] == q * (2 ** (t - j + 1) - 1)
    def moments(points, weight):
        acc = {}
        for x in points:
            ones = [c for c in range(k) if x[c]]; wx = weight(x)
            for i in range(min(t, len(ones)) + 1):
                for S in itertools.combinations(ones, i):
                    acc[S] = acc.get(S, 0) + wx
        return {S: v for S, v in acc.items() if v != 0}
    full = enumerate_all and q * 2 ** (t + 1) <= 6000
    for i in (range(q) if full else range(1)):
        assert moments(cube_of(i), sgn) == {}
    if full:
        d = moments([y_of(i) for i in range(q)], lambda x: -sgn(x))
        assert moments(T, sgn) == d
    did = False
    if brute is not None and k <= brute:
        Z = [x for x in itertools.product((0, 1), repeat=k) if inZ(x)]
        ys = [y_of(i) for i in range(q)]
        def u_at(x):
            tot = Fr(0)
            for i in range(q):
                J = set(pats[i]); y = ys[i]
                a = sum(1 for c in range(r) if x[c] and c in J); b = sum(1 for c in range(r) if x[c] and c not in J)
                w = sum(1 for c in range(r, k) if x[c] != y[c])
                tot -= sgn(y) * u0[(a, b, w)]
            return tot
        uu = {x: u_at(x) for x in Z}
        assert all(abs(v) <= q * gam for v in uu.values())
        d = moments(ys, lambda x: -sgn(x))
        assert moments(Z, lambda x: uu[x]) == d                       # A_Z u = d
        b = moments(Z, lambda x: sum(x) % 2)
        for S, v in d.items(): b[S] = b.get(S, 0) + v
        b = {S: v for S, v in b.items() if v != 0}
        assert moments(Z, lambda x: Fr(1, 2) + uu[x]) == b            # A_Z p = b
        Tset = set(T)
        assert moments(Z, lambda x: (sum(x) % 2) ^ (x in Tset)) == b  # the Boolean table b1 has moments b
        did = True
    return dict(name=fx['name'], k=k, t=t, r=r, q=q, eb=eb, bound=q * gam, gauge_ok=gauge_ok, slack_ok=slack_ok,
                lo=fx['lower_bound'], hi=fx['upper_bound'], budget=2 ** k // 4096, brute=did, full=full)

if __name__ == '__main__':
    args = sys.argv[1:]; brute = None
    if '--brute' in args:
        i = args.index('--brute'); brute = int(args[i + 1]); del args[i:i + 2]
    print('fixture | eps*beta | q*max|u0| | gauge hyp | slack hyp | min repair between | budget | single undo')
    for fn in args:
        r = check(json.load(open(fn)), brute)
        print(f"{r['name']} | {r['eb']} | {float(r['bound']):.3e} | {r['gauge_ok']} | {r['slack_ok']} | {r['lo']} .. {r['hi']} | "
              f"{r['budget']} | {2 ** (r['t'] + 1) - 1}{' | all cubes summed' if r['full'] else ''}{' | point-by-point check done' if r['brute'] else ''}")
