#!/usr/bin/env python3
"""Exact structural test: can the moment fibre of T contain a table that ignores input i?
If g does not depend on x_i then for every S not containing i:  m_{S+i}(g) = m_S(g) / 2.
Tables in T's fibre share T's moments for |S| <= t, so one violated identity with |S| <= t - 1 proves that EVERY table
in the fibre depends on x_i.  A B2 circuit with s gates depends on at most s + 1 inputs, so if more than s + 1 inputs
are forced, no circuit with at most s gates is in the fibre.
Random tables: bit x of T is bit x of random.Random(1000 * k + seed).getrandbits(2^k)."""
import random, sys, math, json
def table(k, seed): return random.Random(1000 * k + seed).getrandbits(1 << k)
def moments(k, T):
    """m[S] = number of x with T(x) = 1 and x containing S, for every S (superset sums)"""
    m = [(T >> x) & 1 for x in range(1 << k)]
    for i in range(k):
        b = 1 << i
        for x in range(1 << k):
            if not x & b: m[x] += m[x | b]
    return m
def forced(k, t, m):
    """for each input i, the first violated identity (S, m_S, m_{S+i}) with |S| <= t - 1, or None"""
    out = []
    for i in range(k):
        w = None
        for S in sorted((S for S in range(1 << k) if not (S >> i) & 1 and bin(S).count('1') <= t - 1), key=lambda S: (bin(S).count('1'), S)):
            if 2 * m[S | (1 << i)] != m[S]: w = (S, m[S], m[S | (1 << i)]); break
        out.append(w)
    return out
if __name__ == '__main__':
    rows = []
    for k in range(10, 17):
        t = math.ceil(math.log2(k)); cap = (1 << k) // (64 * k); nseeds = 20 if k <= 13 else (5 if k <= 15 else 2)
        for seed in range(nseeds):
            T = table(k, seed); m = moments(k, T); f = forced(k, t, m); nf = sum(1 for w in f if w is not None)
            verdict = 'MISSED (exact, structural)' if nf > cap + 1 else 'not decided by this test'
            rows.append(dict(k=k, seed=seed, t=t, cap=cap, ones=m[0], forced_inputs=nf, verdict=verdict,
                             witnesses=[None if w is None else [[j for j in range(k) if (w[0] >> j) & 1], w[1], w[2]] for w in f]))
            print(f'k = {k} seed {seed}: cap {cap}, |T| = {m[0]}, inputs every fibre member must depend on: {nf} of {k}; a circuit under the cap reads at most {cap + 1}: {verdict}', flush=True)
    json.dump(rows, open('dep.json', 'w'))
