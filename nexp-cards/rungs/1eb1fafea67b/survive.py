#!/usr/bin/env python3
"""Project 270 rung 21, card 1eb1fafea67b (self-contained; python3 -I survive.py).
A bottom gate MAJ_n (weights +-1, n odd, threshold at the middle) under a uniform restriction that leaves m of the n
variables free.  The restricted gate is the majority of the m free bits with a shifted threshold; call it ALIVE if
neither value has probability <= delta over the free bits (so it cannot be replaced by a constant at error delta).
Prints Pr[alive] over the fixed bits, exactly from binomial tails (floating point), and its ratio to sqrt(m/n).
Also the exact-constancy probability, to compare with m/sqrt(n)."""
import math
def logC(n, k): return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
def pmf(n):
    return [math.exp(logC(n, k) - n * math.log(2)) for k in range(n + 1)]
def run(n, m, delta):
    fixed = pmf(n - m); free = pmf(m)
    tail = [0.0] * (m + 2)                      # tail[k] = Pr[free ones >= k]
    for k in range(m, -1, -1): tail[k] = tail[k + 1] + free[k]
    need_total = (n + 1) // 2                   # majority iff ones >= (n+1)/2
    alive = 0.0; nonconst = 0.0
    for f, pf in enumerate(fixed):
        need = need_total - f                   # ones needed among the free bits
        if need <= 0: p1 = 1.0
        elif need > m: p1 = 0.0
        else: p1 = tail[need]
        if 0.0 < p1 < 1.0 and 1 <= need <= m: nonconst += pf
        if delta < p1 < 1 - delta: alive += pf
    return alive, nonconst
print("n      m     p=m/n    Pr[alive, delta=0.1]  ratio to sqrt(p)   Pr[alive, delta=0.01]  ratio   Pr[not constant]  ratio to m/sqrt(n)")
for n in (1001, 4001, 16001):
    for frac in (0.01, 0.04, 0.1, 0.25):
        m = int(n * frac)
        a1, nc = run(n, m, 0.1); a2, _ = run(n, m, 0.01); p = m / n
        print(f"{n:<6d} {m:<5d} {p:<8.3f} {a1:<21.4f} {a1/math.sqrt(p):<18.3f} {a2:<22.4f} {a2/math.sqrt(p):<7.3f} {nc:<17.4f} {nc/(m/math.sqrt(n)):.3f}")
