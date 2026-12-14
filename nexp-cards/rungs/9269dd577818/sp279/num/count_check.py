#!/usr/bin/env python3
"""Project 279: check of N_j 2^(t j) >= 2^n N_(j-1) (j = 1, 2, 3) and of the degenerate bound on random maps of
degree <= 2 with linear and constant terms (python3 -I count_check.py). N_j counts all (x, u_1..u_j) with Q constant
on the cube; D_j counts those with dependent directions."""
import random, itertools
random.seed(11)
def rank(vs):
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)
for (n, t, trials) in ((4, 1, 8), (4, 2, 8), (5, 1, 4), (5, 2, 4), (5, 3, 4)):
    allok = True; sample = None
    for trial in range(trials):
        coef = [[random.getrandbits(t) for j in range(n)] for i in range(n)]; const = random.getrandbits(t)
        Q = [0]*(1 << n)
        for x in range(1 << n):
            bits = [i for i in range(n) if (x >> i) & 1]; s = const
            for a in range(len(bits)):
                for b in range(a, len(bits)): s ^= coef[bits[a]][bits[b]]
            Q[x] = s
        Ns = [1 << n]; Ds = [0]
        for j in (1, 2, 3):
            if n == 5 and j == 3: break
            tot = 0; dep = 0
            for us in itertools.product(range(1 << n), repeat=j):
                span = [0]
                for u in us: span = span + [s ^ u for s in span]
                c = sum(1 for x in range(1 << n) if all(Q[x ^ s] == Q[x] for s in span))
                tot += c
                if rank(list(us)) < j: dep += c
            Ns.append(tot); Ds.append(dep)
        ok = all(Ns[j] * 2**(t*j) >= 2**n * Ns[j-1] for j in range(1, len(Ns))) and \
             all(Ds[j] <= j * 2**(j-1) * Ns[j-1] for j in range(1, len(Ns)))
        allok = allok and ok; sample = (Ns, Ds)
    print("n=%d t=%d: %d random maps, both inequalities hold in all: %s; last sample N_j=%s D_j=%s" % (n, t, trials, allok, sample[0], sample[1]), flush=True)
