#!/usr/bin/env python3
# Exponent-aware crude count for n = p^a q^b r^c: max over X of S(X)/X, using the exact
# parametrisation (each prime strictly lowest on one of X, E, E').  Float.
import sys
def smax(ps, ex):
    best = (0, None)
    idx = range(3)
    import itertools
    for X in itertools.product(*[range(e + 1) for e in ex]):
        tot = 0.0
        for si, ti, ui in itertools.permutations(idx):
            s, t, u = ps[si], ps[ti], ps[ui]
            for j in range(1, ex[si] - X[si] + 1):
                P = s**j
                At = sum(t**-k for k in range(1, X[ti] + 1) if t**k > P)
                if At == 0: break
                Au = sum(u**-k for k in range(1, X[ui] + 1) if u**k > P)
                if Au == 0: break
                tot += P * At * Au
        if tot > best[0]: best = (tot, X)
    return best
ps = tuple(map(int, sys.argv[1].split(',')))
for E in map(int, sys.argv[2:]):
    v, X = smax(ps, (E, E, E))
    print(ps, "all exponents", E, "max S/X = %.4f at X exps %s" % (v, X))
