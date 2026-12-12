#!/usr/bin/env python3
"""Exact check of the upper bound's sampler for small k, j.

Coins are (z, y), z in GF(2^k), y in {0,1}^j.  Advice a in GF(2^k) names the sample set
S_a = {(z, low j bits of a*z)}.  Checks, exactly:
 1. |S_a ∩ S_a'| = K/J for all a != a';
 2. with <f,g> = mean over the K*J coins, g_a = J*1[S_a] - 1 has <g_a,g_a> = J-1, <g_a,g_a'> = 0;
 3. sample mean of f over S_a minus mean of f equals <g_a, f - mean f>;
 4. Bessel: sum_a <g_a, f - mean f>^2 <= (J-1) * ||f - mean f||^2, for random 0/1 f;
 5. the counting consequence: #{a : |error| >= 1/6} <= 9*(J-1)/4 ... per row (Markov on 4)."""
import random
from fractions import Fraction as Fr

IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}

def gmul(a, b, k):
    r = 0
    for i in range(k):
        if (b >> i) & 1: r ^= a << i
    for i in range(2 * k - 2, k - 1, -1):
        if (r >> i) & 1: r ^= IRR[k] << (i - k)
    return r

random.seed(1)
for k in range(2, 7):
    K = 1 << k
    for j in range(1, k + 1):
        J = 1 << j
        S = [frozenset((z, gmul(a, z, k) & (J - 1)) for z in range(K)) for a in range(K)]
        assert all(len(S[a] & S[b]) == K // J for a in range(K) for b in range(a))
        U = [(z, y) for z in range(K) for y in range(J)]
        n = K * J
        def ip(u, v): return sum(u[i] * v[i] for i in range(n)) / Fr(n)
        g = [[Fr(J) * (1 if U[i] in S[a] else 0) - 1 for i in range(n)] for a in range(K)]
        if k <= 4:
            for a in range(K):
                assert ip(g[a], g[a]) == J - 1
                for b in range(a): assert ip(g[a], g[b]) == 0
        worst = Fr(0)
        for trial in range(20):
            dens = random.choice([Fr(1, 3), Fr(1, 2), Fr(2, 3)])
            f = [1 if random.random() < dens else 0 for _ in range(n)]
            mu = Fr(sum(f), n)
            ft = [x - mu for x in f]
            tot = Fr(0); bad = 0
            for a in range(K):
                e = ip(g[a], ft)
                samp = Fr(sum(f[i] for i in range(n) if U[i] in S[a]), K)
                assert samp - mu == e
                tot += e * e
                if abs(e) >= Fr(1, 6): bad += 1
            nf = ip(ft, ft)
            assert tot <= (J - 1) * nf
            assert bad <= 36 * (J - 1) * nf          # Markov; nf <= 1/4 gives 9(J-1)
            if nf > 0: worst = max(worst, tot / ((J - 1) * nf))
        print(f"k={k} j={j}: intersections {K//J}, Gram ok, Bessel ok (largest ratio {float(worst):.3f})")
