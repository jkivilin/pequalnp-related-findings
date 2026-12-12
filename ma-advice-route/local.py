#!/usr/bin/env python3
"""Project 179, part B addendum (post 20344019, local maps with overlapping contexts): exact small checks.

Variables: a = 5 bits, then m = 4 blocks b_i of d = 2 bits, then 1 unused b bit (W = 14).
G_i(a|A_i, b_i) is one bit (image size <= 2^(d-1)); the contexts A_i overlap; H is arbitrary.
M1  lambda_i(a, t_i) (fiber formula) is the squared norm of the projection of the character on
    the functions of G_i; its average over t_i is (number of fibers)/2^d <= 1/2.
M2  For every t = (t_1..t_m, 0): the b-marginal of D at t is <= E_a prod_i lambda_i(a, t_i).
M3  The potential E_a (sum_i (lambda_i - mean_i))^(2q), q = 1, 2: a term computed on the union of
    the contexts only equals the full average; conditional expectations give a final t with
    potential <= the initial expectation; Pr_a[sum lambda > 3m/4] <= potential/(m/4)^(2q); and
    marginal(t) <= (3/4)^m + that probability."""
import itertools, random
from fractions import Fraction as Fr
random.seed(1792)
par = lambda x: bin(x).count("1") & 1
NA, M, Dd = 5, 4, 2; W = NA + M * Dd + 1
def wht(tab):
    f = list(tab); h = 1
    while h < len(f):
        for i in range(0, len(f), 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    return f
tot_t = 0; stats = []
for trial in range(6):
    A = [random.sample(range(NA), 3) for _ in range(M)]          # overlapping contexts
    G = [[[random.randrange(2) for _ in range(1 << Dd)] for _ in range(8)] for _ in range(M)]     # G[i][context][b_i]
    if trial % 2: G[0] = [[x & 1 for x in range(4)] for _ in range(8)]                               # one block ignores its context
    def ctx(i, a): return sum(((a >> A[i][j]) & 1) << j for j in range(3))
    lam = [[[None] * 4 for _ in range(1 << NA)] for _ in range(M)]; mean = [[None] * (1 << NA) for _ in range(M)]
    for i in range(M):
        for a in range(1 << NA):
            g = G[i][ctx(i, a)]; fibers = [[x for x in range(4) if g[x] == v] for v in (0, 1)]; fibers = [F for F in fibers if F]
            for t in range(4):
                lam[i][a][t] = sum(Fr(sum(1 - 2 * par(t & x) for x in F) ** 2, 4 * len(F)) for F in fibers)
                # M1: projection norm computed directly
                proj = [Fr(sum(1 - 2 * par(t & y) for y in F), len(F)) for x in range(4) for F in fibers if x in F]
                assert lam[i][a][t] == sum(p * p for p in proj) / 4
            mean[i][a] = sum(lam[i][a]) / 4; assert mean[i][a] == Fr(len(fibers), 4) <= Fr(1, 2)
    Ht = [random.randrange(2) for _ in range(1 << (NA + 1 + M))]
    Dt = []
    for x in range(1 << W):
        a = x & 31; bs = [(x >> (NA + Dd * i)) & 3 for i in range(M)]; un = x >> (NA + Dd * M)
        Dt.append(Ht[a | (un << NA) | (sum(G[i][ctx(i, a)][bs[i]] << i for i in range(M)) << (NA + 1))])
    f = wht(Dt); bmask = ((1 << (M * Dd + 1)) - 1) << NA
    def marginal(ts): 
        val = sum(ts[i] << (NA + Dd * i) for i in range(M))
        return Fr(sum(c * c for al, c in enumerate(f) if al & bmask == val), 4 ** W)
    def prodbound(ts):
        out = Fr(0)
        for a in range(1 << NA):
            p = Fr(1)
            for i in range(M): p *= lam[i][a][ts[i]]
            out += p
        return out / (1 << NA)
    for ts in itertools.product(range(4), repeat=M):
        assert marginal(ts) <= prodbound(ts); tot_t += 1         # M2
    for q in (1, 2):
        def X(i, a, t): return lam[i][a][t] - mean[i][a]
        def cond_phi(fixed):                                     # E over a and the free t_i of (sum_i X_i)^(2q)
            free = [i for i in range(M) if i >= len(fixed)]; tot = Fr(0)
            for a in range(1 << NA):
                base = sum(X(i, a, fixed[i]) for i in range(len(fixed)))
                for ts in itertools.product(range(4), repeat=len(free)):
                    tot += (base + sum(X(i, a, t) for i, t in zip(free, ts))) ** (2 * q)
            return tot / ((1 << NA) * 4 ** len(free))
        init = cond_phi([]); fixed = []
        for i in range(M):
            vals = [cond_phi(fixed + [t]) for t in range(4)]; assert min(vals) <= cond_phi(fixed)
            fixed.append(vals.index(min(vals)))
        final = cond_phi(fixed); assert final <= init
        bad = Fr(sum(1 for a in range(1 << NA) if sum(lam[i][a][fixed[i]] for i in range(M)) > Fr(3 * M, 4)), 1 << NA)
        assert bad <= final / Fr(M, 4) ** (2 * q)
        mg = marginal(fixed); assert mg <= Fr(3, 4) ** M + bad
        if q == 1:                                               # a pair term on the union of two contexts only
            i, j = 0, 1; un = sorted(set(A[i]) | set(A[j])); acc = Fr(0)
            for bits in itertools.product(range(2), repeat=len(un)):
                a = sum(b << pos for b, pos in zip(bits, un))
                acc += sum(X(i, a, t) for t in range(4)) / 4 * sum(X(j, a, t) for t in range(4)) / 4 if i != j else 0
            full = sum(sum(X(i, a, t) for t in range(4)) / 4 * sum(X(j, a, t) for t in range(4)) / 4 for a in range(1 << NA))
            assert acc / (1 << len(un)) == full / (1 << NA) == 0   # mean-zero factors: a singleton index vanishes for every a
            acc2 = Fr(0); t0 = fixed[0]
            for bits in itertools.product(range(2), repeat=len(un)):
                a = sum(b << pos for b, pos in zip(bits, un)); acc2 += X(i, a, t0) * X(j, a, fixed[1])
            assert acc2 / (1 << len(un)) == sum(X(i, a, t0) * X(j, a, fixed[1]) for a in range(1 << NA)) / (1 << NA)
        stats.append((q, float(init), float(final), float(bad), float(mg)))
print(f"M1, M2: 6 instances (5 context bits, 4 blocks of 2 bits, contexts of 3 overlapping bits, arbitrary H): fiber formula = projection norm; mean = fibers/4 <= 1/2; "
      f"marginal(t) <= E_a prod lambda_i for all {tot_t} choices of t")
for q in (1, 2):
    ss = [s for s in stats if s[0] == q]
    print(f"M3, q = {q}: initial potential {min(s[1] for s in ss):.3f}..{max(s[1] for s in ss):.3f}; after conditional expectations {min(s[2] for s in ss):.3f}..{max(s[2] for s in ss):.3f} (never larger); "
          f"Pr_a[sum lambda > 3m/4] at most {max(s[3] for s in ss):.3f} <= Markov bound; marginal at the chosen t at most {max(s[4] for s in ss):.4f} <= (3/4)^m + Pr")
