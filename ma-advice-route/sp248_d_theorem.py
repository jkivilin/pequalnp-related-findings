#!/usr/bin/env python3
"""Side project 248, item (8), (mine) numerical sanity test of 20354766 on toy menus (float, HiGHS LP).
For nested threshold tests T_i = [class >= i] (plus a top-class test) and the constant, the exact optimum
C_b over nonnegative mixtures of test words of total price <= b is an LP; by block symmetry it reduces to
word types x class types (exact reduction).  We compare C_b^(1/b) with sup_lambda L(lambda), check the
lower bound C_b >= L(lambda)^b, and look at the strict case (C_b -> 1).  Illustration only (float)."""
import math
from itertools import product

import numpy as np
from scipy.optimize import linprog


def comps(b, k):
    """all k-tuples of nonnegative ints summing to b"""
    if k == 1:
        yield (b,)
        return
    for i in range(b + 1):
        for rest in comps(b - i, k - 1):
            yield (i,) + rest


def solve_Cb(probs, vals, prices, b):
    """classes r = 0..K-1 with probabilities probs, score vals[r]; tests: letter 0 = constant (price 0),
    letter i >= 1 = [class >= i] with price prices[i].  Returns C_b (normalized optimal mean)."""
    K = len(probs)
    mu = sum(p * v for p, v in zip(probs, vals))
    q = [1.0] + [sum(probs[i:]) for i in range(1, K)]
    words = [w for w in comps(b, K) if sum(w[i] * prices[i] for i in range(1, K)) <= b + 1e-12]
    classes = [k for k in comps(b, K) if k[0] == 0 and all(vals[r] > 0 for r in range(K) if k[r])]
    # only classes with positive score need a constraint (others: RHS 0, automatically satisfied)
    A = np.zeros((len(classes), len(words)))
    rhs = np.zeros(len(classes))
    for ci, k in enumerate(classes):
        rhs[ci] = math.prod((vals[r] / mu) ** k[r] for r in range(K))
        for wi, n in enumerate(words):
            # valid arrangements: fill most restrictive letters first
            valid = 1
            avail = 0
            for i in range(K - 1, 0, -1):
                avail += k[i]
                if n[i] > avail:
                    valid = 0
                    break
                valid *= math.comb(avail, n[i])
                avail -= n[i]
            if not valid:
                continue
            total = math.factorial(b)
            for i in range(K):
                total //= math.factorial(n[i])
            # normalized variable beta = alpha * prod q^n / mu^b; coefficient = (valid/total) / prod q^n
            A[ci, wi] = valid / total / math.prod(q[i] ** n[i] for i in range(K))
    res = linprog(np.ones(len(words)), A_ub=-A, b_ub=-rhs, bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    return res.fun


def L_of(probs, vals, prices, lam):
    K = len(probs)
    mu = sum(p * v for p, v in zip(probs, vals))
    q = [1.0] + [sum(probs[i:]) for i in range(1, K)]
    cost = [q[i] / mu * 2 ** (lam * (prices[i] - 1)) for i in range(K)]
    rows = [r for r in range(K) if probs[r] > 0 and vals[r] > 0]
    A = np.array([[1.0 if (i == 0 or i <= r) else 0.0 for i in range(K)] for r in rows])
    res = linprog(cost, A_ub=-A, b_ub=-np.array([vals[r] for r in rows], dtype=float), bounds=(0, None),
                  method="highs")
    return res.fun, res.x


def corollary(probs, vals, prices, lam):
    K = len(probs)
    mu = sum(p * v for p, v in zip(probs, vals))
    q = [sum(probs[i:]) for i in range(K)]
    return sum(min(1.0, q[j] * 2 ** (lam * prices[j])) for j in range(1, K)) * 2 ** -lam / mu


toys = {
    # symmetric 2x2 over GF(2): ranks 0,1,2 with 1,3,4 points; N = [rank>=1] (failure flag degree 3),
    # A = [rank 2] = det (degree 2)
    "sym2x2": ([1 / 8, 3 / 8, 4 / 8], [0, 1, 2], [0, 3 * math.log2(8 / 7), 2.0], 60),
    # uniform upper-triangular 3x3 thresholds at the post's table prices (strict case)
    "tri3": ([1 / 64, 17 / 64, 38 / 64, 8 / 64], [0, 1, 2, 3], [0, .137, 1.55, 3.0], 22),
}
for name, (probs, vals, prices, bmax) in toys.items():
    lams = [i / 1000 for i in range(0, 3001)]
    Ls = [L_of(probs, vals, prices, l)[0] for l in lams]
    supL = max(Ls)
    lstar = lams[Ls.index(supL)]
    cor = max(corollary(probs, vals, prices, l) for l in lams[1:])
    print(f"[{name}] sup L = {supL:.6f} at lambda = {lstar}; L(0) = {Ls[0]:.6f}; "
          f"max over lambda>0 of the threshold-corollary bound = {cor:.6f}")
    # small-lambda optimal vertex
    _, x = L_of(probs, vals, prices, 1e-4)
    q = [1.0] + [sum(probs[i:]) for i in range(1, len(probs))]
    mu = sum(p * v for p, v in zip(probs, vals))
    print(f"   optimal rule at lambda = 1e-4: a = {np.round(x, 6).tolist()}, mass = {sum(x[i]*q[i] for i in range(len(q)))/mu:.6f}")
    worst = math.inf
    prev = None
    rows = []
    for b in list(range(1, 11)) + list(range(12, bmax + 1, 2)):
        Cb = solve_Cb(probs, vals, prices, b)
        # lower bound check C_b >= L(lambda)^b for every grid lambda
        lb = max(L ** b for L in Ls[::10])
        worst = min(worst, Cb / lb)
        rows.append(f"b={b}: C_b={Cb:.6f}, C_b^(1/b)={Cb ** (1 / b):.6f}")
    print("   " + "; ".join(rows))
    print(f"   min over b of C_b / max_lambda L(lambda)^b = {worst:.6f} (must be >= 1 up to float error)")
