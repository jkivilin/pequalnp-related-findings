import sys, math, json
from math import comb
from fractions import Fraction as Fr
from gen_slice import float_lp, fixture
for k in [int(a) for a in sys.argv[1:]]:
    t = math.ceil(math.log2(k)); j = t - 1
    eb = 2.0 ** (-math.ceil(k / 8) - math.ceil(k / 4))
    best = None
    for r in range(j + 1, min(k - t - 2, 3 * t + 4)):
        try:
            _, g = float_lp(k, r, j, t)
        except AssertionError:
            continue
        q = min(int(0.999 * eb / g), comb(r, j), 2 ** (k - r - 2))
        if best is None or q > best[0]: best = (q, r)
    q, r = best
    fx = fixture(k, r)
    json.dump(fx, open(f'fixtures/{fx["name"]}.json', 'w'), indent=1)
    print(fx['name'], 'u0_max', float(Fr(fx['u0_max'])), 'q', fx['q'], 'C(r,j)', comb(r, j), 'gauge', fx['gauge_hypothesis_holds'], 'bounds', fx['lower_bound'], fx['upper_bound'], flush=True)
