#!/usr/bin/env python3
# Side project 244 (mine): relative cost of the 20354035 cover at finite b, with its exact
# floors, in floating point (log domain). Illustrates how small the 2^(-Omega(b)) rates are.
# Components: A test (code lemma, d = floor(.6m)) for .1b < m <= .22b, exact determinants
# for m <= .1b; B test with floor(c n) parity checks; tail rescaling for r <= .8; separate
# layer covers for r > .8 with m = floor(.22b).
import math
import numpy as np

LN2 = math.log(2)


def lbinom(n, k):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def log_rhoA(m):
    """ln of (mean/2^-m)/(1-fail) for the code-lemma A test on m blocks (upper bound on mean)."""
    d = (6 * m) // 10
    mean_rel = 1 + math.exp(m * math.log(1.5) - d * LN2)  # upper bound 1 + 2^-d (3/2)^m
    if m >= 2000:  # union bound: fail <= (5/4)^m 2^-d
        fail = math.exp(m * math.log(1.25) - d * LN2)
        return math.log(mean_rel) - math.log1p(-fail)
    # exact failure: sum_s Bin(m,1/4)(s) * (1 - prod_{i<s}(1-2^(i-d)))
    s = np.arange(m + 1)
    logb = np.array([lbinom(m, int(t)) for t in s]) + s * math.log(0.25) + (m - s) * math.log(0.75)
    lp = np.zeros(m + 1)
    acc = 0.0
    for t in range(m + 1):
        lp[t] = acc
        if t < d:
            acc += math.log1p(-2.0 ** (t - d))
        else:
            acc = -math.inf
    fail = float(np.sum(np.exp(logb) * (-np.expm1(lp))))
    if fail >= 1:
        return math.inf
    return math.log(mean_rel) - math.log1p(-fail)


def log_rhoB(n, c):
    q = math.floor(c * n)
    return math.log1p(math.expm1(n * math.log(4 / 3)) * 2.0 ** (-q)) if n * math.log(4 / 3) < 700 else \
        math.log1p(math.exp(n * math.log(4 / 3) - q * LN2))


def lse(xs):
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def total(b, c=0.41504, pA=0.22):
    M = math.floor(pA * b)
    terms = []
    cacheA = {}
    for m in range(M + 1):
        la = 0.0 if m <= b // 10 else cacheA.setdefault(m, log_rhoA(m))
        terms.append(lbinom(b, m) + m * math.log(0.25) + (b - m) * math.log(9 / 8) + la + log_rhoB(b - m, c))
    retained = lse(terms) - b * math.log(11 / 8)
    # tail rescaling: min over h <= .8b of Pr[Bin(h,1/4) <= M] is at h = floor(.8b)
    h0 = math.floor(0.8 * b)
    tail = lse([lbinom(h0, t) + (h0 - t) * math.log(0.75) + t * math.log(0.25) for t in range(M + 1, h0 + 1)]) \
        if h0 > M else -math.inf
    retained -= math.log1p(-math.exp(tail))
    la = log_rhoA(M) + log_rhoB(b - M, c)
    layers = []
    for h in range(h0 + 1, b + 1):
        layers.append(h * LN2 + lbinom(b, M) - lbinom(h, M) + (b - h) * math.log(1.5)
                      - M * LN2 + (b - M) * math.log(0.75) + la - b * math.log(11 / 8))
    return retained, lse(layers), tail


print("relative cost of the full 20354035 cover = retained part + layer part (both / (11/8)^b)")
for c in (0.41504, 0.4153):
    print(f"-- B-test parity rate c = {c}")
    for b in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
        r, l, t = total(b, c)
        print(f"b={b:>8}: retained ratio {math.exp(r):.6g}, layer part {math.exp(l):.3e}, "
              f"tail Pr[Bin(.8b,1/4)>.22b] {math.exp(t):.3e}, total-1 = {math.expm1(r) + math.exp(l):.3e}")
