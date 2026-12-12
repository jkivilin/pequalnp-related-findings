#!/usr/bin/env python3
"""Project 214 (post 20349989): exact toy check of the conditioned block resampling.

Toy: N = 4 bits per side, r = 2 parity checks, blanks {(x, y): Hx = Hy}; site i = x_0 with its value held fixed;
the other 7 coordinates are assigned to K = 3 bins (bin 1 also contains i); f = sign of a random real polynomial of
degree <= 2 in all 8 bits.  Everything is enumerated exactly with fractions.
 T1  Given the vector of bin contributions (H x_bin + H y_bin), the conditional law of a uniform blank with x_0 = v is the
     product of uniform laws on the bins' fibres (all assignments of one instance, exhaustive).
 T2  rho_k := Pr[f(z) != f(z with the filling of bin k resampled from its fibre)]; bin 1 resamples its coordinates other
     than i.  Averaged over ALL 3^7 assignments, rho_1 = rho_2 = rho_3 exactly.
 T3  With two fillings per bin and selector bits, the hybrid is a function of K selectors whose expected influence of
     selector k equals rho_k (exact for sampled assignments), and it is a PTF of degree <= 2 (it is f composed with a
     substitution of constants, selectors and negated selectors).
 T4  The modal predictor (given partition, outside bits and own bit) errs with probability <= the disagreement
     probability of two independent fillings of bin 1."""
import itertools, random
from fractions import Fraction
from collections import defaultdict
random.seed(214)

N, r, K = 4, 2, 3
def run(seed):
    rnd = random.Random(seed)
    while True:
        H = [rnd.randrange(1, 4) for _ in range(N)]                   # columns in F_2^2
        if len(set(H)) >= 2: break
    cols = H + H                                                     # coordinate c in 0..7: x_c or y_(c-4), column cols[c]
    coef = {m: rnd.gauss(0, 1) for d in range(3) for m in itertools.combinations(range(2 * N), d)}
    def f(z):
        s = 0.0
        for m, c in coef.items():
            t = c
            for j in m: t *= (1 - 2 * z[j])
            s += t
        return 1 if s >= 0 else 0
    v = rnd.randint(0, 1)
    blanks = [z for z in itertools.product((0, 1), repeat=2 * N) if z[0] == v and
              (sum(cols[c] for c in range(2 * N) if z[c]) % 2 == 0 if False else True)]
    def syn(z, idxs):
        s = 0
        for c in idxs:
            if z[c]: s ^= cols[c]
        return s
    blanks = [z for z in itertools.product((0, 1), repeat=2 * N) if z[0] == v and syn(z, range(2 * N)) == 0]
    fv = {z: f(z) for z in blanks}; others = list(range(1, 2 * N))
    def rho(T):
        """Pr[f(z) != f(z')] for z uniform, z' = z with the T part resampled uniformly given everything outside T."""
        classes = defaultdict(list)
        for z in blanks: classes[tuple(z[c] for c in range(2 * N) if c not in T)].append(fv[z])
        tot = Fraction(0)
        for vals in classes.values():
            n1 = sum(vals); n = len(vals); tot += Fraction(n, len(blanks)) * Fraction(2 * n1 * (n - n1), n * n)
        return tot
    def modal_err(T):
        classes = defaultdict(list)
        for z in blanks: classes[tuple(z[c] for c in range(2 * N) if c not in T)].append(fv[z])
        return sum(Fraction(min(sum(vs), len(vs) - sum(vs)), len(blanks)) for vs in classes.values())
    # T2: all assignments
    sums = [Fraction(0)] * K; cnt = 0; t1 = 0; t4 = True
    for assign in itertools.product(range(K), repeat=len(others)):
        bins = [[c for c, b in zip(others, assign) if b == k] for k in range(K)]
        for k in range(K): sums[k] += rho(frozenset(bins[k]))
        cnt += 1
        if cnt % 97 == 0:
            # T1: product structure given contributions
            byc = defaultdict(list)
            for z in blanks: byc[tuple(syn(z, bins[k]) for k in range(K))].append(z)
            for cvec, zs in byc.items():
                parts = [set(tuple(z[c] for c in bins[k]) for z in zs) for k in range(K)]
                prod = 1
                for k in range(K):
                    fib = [bits for bits in itertools.product((0, 1), repeat=len(bins[k])) if syn_bits(bits, bins[k], cols) == cvec[k]]
                    assert parts[k] == set(fib); prod *= len(fib)
                assert prod == len(zs) == len(set(zs))
            t1 += 1; t4 = t4 and modal_err(frozenset(bins[0])) <= rho(frozenset(bins[0]))
            # T3: expected influence of selector k equals rho_k (exact: average over pairs of fillings)
            byc_fill = {cvec: [[tuple(z[c] for c in bins[k]) for z in zs] for k in range(K)] for cvec, zs in byc.items()}
            for k in range(K):
                tot = Fraction(0)
                for cvec, zs in byc.items():
                    w = Fraction(len(zs), len(blanks)); fibs = [sorted(set(p)) for p in byc_fill[cvec]]
                    acc = 0; n = 0
                    for z in zs[:]:
                        for alt in fibs[k]:
                            z2 = list(z)
                            for c, bit in zip(bins[k], alt): z2[c] = bit
                            acc += fv[z] != fv[tuple(z2)]; n += 1
                    tot += w * Fraction(acc, n)
                assert tot == rho(frozenset(bins[k]))
    means = [s / cnt for s in sums]; assert means[0] == means[1] == means[2]
    return means[0], cnt, t1, t4
def syn_bits(bits, idxs, cols):
    s = 0
    for b, c in zip(bits, idxs):
        if b: s ^= cols[c]
    return s
for seed in range(6):
    m, cnt, t1, t4 = run(seed)
    print(f"instance {seed}: over all {cnt} assignments the mean of rho_k is the same for k = 1, 2, 3: {float(m):.6f} (exact equality); product structure and selector influences exact on {t1} sampled assignments; modal error <= disagreement: {t4}")
print("1 - 4/32 - 2^-10 - 2^-22 =", 1 - 4 / 32 - 2 ** -10 - 2 ** -22, "; 1/sum_{j<=4} C(64,j) =", 1 / 679121, "> 2^-22 =", 2 ** -22)
