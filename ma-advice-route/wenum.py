#!/usr/bin/env python3
"""Project 189, part A (post 20346547, second half): exact small checks of the weight-enumerator bound.

E1  Mean-weight lemma: for W = support of f with deg f <= R - h, c = log2|W| - h, and every coordinate
    set I with T_I nonempty: mean weight on T_I >= (log2|T_I| - c)/2.  All 2^R sets I for random
    polynomials and XORs of flats (R = 9, 10).
E2  Light points: with j and tests as in the proof, #{x in T_I : |x| <= j} <= (survivors)/2.
E3  The enumerator bound log2 sum_{x in W} p^|x| <= c + h p^alpha, alpha = 1/(2 ln 2), on a grid of p; the ODE
    step: u(p) = log2 M(p) - c has u(p)/p^alpha nondecreasing.  Equality case: a coordinate flat at p = 1.
E4  The ball consequence: the constant 3 - 2 ln 2, and the exponent at sample sizes."""
import itertools, random
from math import log2, log, comb, ceil, floor
random.seed(189)
par = lambda x: bin(x).count("1") & 1
ALPHA = 1 / (2 * log(2))
def anf(table, v):
    a = list(table)
    for i in range(v):
        for x in range(1 << v):
            if (x >> i) & 1: a[x] ^= a[x ^ (1 << i)]
    return a
def supports(R, h, kind):
    if kind == "poly":
        co = [1 if (bin(m).count("1") <= R - h and random.random() < random.choice((0.03, 0.2, 0.5))) else 0 for m in range(1 << R)]
        tab = anf(co, R)
    elif kind == "flats":
        tab = [0] * (1 << R)
        for _ in range(random.randint(1, 6)):
            forms = []
            while len(forms) < R - h:
                l = random.getrandbits(R)
                if l and l not in forms: forms.append(l)
            rhs = [random.randrange(2) for _ in forms]
            for x in range(1 << R):
                if all(par(l & x) == b for l, b in zip(forms, rhs)): tab[x] ^= 1
    else:                                                        # a coordinate flat of dimension h
        tab = [1 if x >> h == 0 else 0 for x in range(1 << R)]
    a = anf(tab, R); assert max((bin(m).count("1") for m in range(1 << R) if a[m]), default=0) <= R - h
    return [x for x in range(1 << R) if tab[x]]
def subset_sums(W, R):
    """N[I] = #{x in W : x subset of I}, S[I] = sum of weights over those x (zeta transform)"""
    Nn = [0] * (1 << R); S = [0] * (1 << R)
    for x in W: Nn[x] += 1; S[x] += bin(x).count("1")
    for i in range(R):
        for I in range(1 << R):
            if (I >> i) & 1: Nn[I] += Nn[I ^ (1 << i)]; S[I] += S[I ^ (1 << i)]
    return Nn, S
cases = 0; tight = 0; e3 = 0; worst_gap = 9.0; light = 0
for trial in range(24):
    kind = ("poly", "flats", "coordinate flat")[trial % 3]; R = random.choice((9, 10)); h = random.randint(3, 6)
    W = supports(R, h, kind)
    if not W: continue
    c = log2(len(W)) - h; Nn, S = subset_sums(W, R)
    for I in range(1 << R):                                      # E1, all coordinate sets
        if Nn[I]:
            mean = S[I] / Nn[I]; bound = (log2(Nn[I]) - c) / 2
            assert mean >= bound - 1e-9; cases += 1; tight += abs(mean - bound) < 1e-9
    k = ceil(log2(len(W)))                                       # E2 on a few sets, with |W| <= 2^k
    for rep in range(8):
        I = random.getrandbits(R) | random.getrandbits(R)
        if Nn[I] < 2: continue
        TI = [x for x in W if x & ~I == 0]
        for j in range(0, (h - 1) // 2 + 1):
            cc = h - 1 - 2 * j; forms = [random.getrandbits(R) & ~I for _ in range(cc)]
            surv = [x for x in W if all(par(l & x) == 0 for l in forms)]
            assert 2 * sum(1 for x in TI if bin(x).count("1") <= j) <= len(surv); light += 1
    wt = [0] * (R + 1)                                           # E3
    for x in W: wt[bin(x).count("1")] += 1
    prev = None
    for i in range(1, 201):
        p = i / 200; Mp = sum(wt[w] * p ** w for w in range(R + 1)); u = log2(Mp) - c
        assert u <= h * p ** ALPHA + 1e-9; worst_gap = min(worst_gap, h * p ** ALPHA - u)
        if prev is not None: assert u / p ** ALPHA >= prev - 1e-9
        prev = u / p ** ALPHA; e3 += 1
print(f"E1  {cases} (support, I) cases over 24 supports (random polynomials, XORs of flats, coordinate flats; R = 9, 10): mean weight on T_I >= (log2|T_I| - c)/2, with equality in {tight} cases")
print(f"E2  {light} (I, j) cases: the points of T_I of weight <= j number at most half the survivors")
print(f"E3  {e3} (support, p) cases on the grid p = 1/200 .. 1: log2 M(p) <= c + h p^alpha, u(p)/p^alpha nondecreasing; least slack {worst_gap:.2e} (equality at p = 1)")
print(f"E4  alpha = 1/(2 ln 2) = {ALPHA:.5f}; 3 - 2 ln 2 = {3 - 2 * log(2):.5f}")
for lg in (10, 20, 40, 80):
    n = 2 ** lg; t = n // lg
    for C in (1.0, 1.5, 1.6):
        h = n * n - floor(C * n); ballexp = t * log2(n ** 4 / t); bw = C * n + t + (t / ALPHA) * log2(h / t)
        print(f"    n = 2^{lg}, C = {C}: log2 of the ball >= {ballexp / n:.4f} n; log2 of the covered part <= {bw / n:.4f} n; fraction <= 2^(-{(ballexp - bw) / n:.4f} n)")
