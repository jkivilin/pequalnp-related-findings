#!/usr/bin/env python3
"""Exact checks for project 139 (bundle parities), rational arithmetic.

B1.  The restriction.  Per bundle of B bits one uniformly random position stays free and the
     others get fair bits.  For a monomial given by its variables (bundle, position), with
     repeated bundles allowed: by full enumeration of the restriction,
       E[ 1_survives * (B/2)^(live count) ] <= 1   and   Pr[survives with live count >= t] <= (2/B)^t.
     "Survives" = every frozen factor is 1.
B2.  The parity of a bundle equals its free bit plus a constant, and with the free bits
     uniform the parities are uniform and independent (small exhaustive case).
B3.  The exponent: max of beta*c subject to beta + c <= 1 is 1/4; and the table of
     (log n - r)(r + 1) against r, whose maximum is at r = (log n)/2.
B4.  The obstruction of DONE.md section 2: for the complete polynomial of degree r+1 on v
     variables (one per bundle), the probability that some monomial has all its variables
     live is Pr[Bin(v, 1/B) >= r + 1]; table against v/B."""
import itertools, random
from fractions import Fraction as Fr
from math import comb

def check_monomial(B, vars_):
    bundles = sorted({b for b, _ in vars_})
    E = Fr(0); tail = {}
    d = len(vars_)
    for free in itertools.product(range(B), repeat=len(bundles)):
        fr = dict(zip(bundles, free))
        live = [v for v in vars_ if fr[v[0]] == v[1]]
        j = len(live)
        psurv = Fr(1, 2 ** (d - j))                       # frozen factors all one
        pr = Fr(1, B ** len(bundles)) * psurv
        E += pr * Fr(B, 2) ** j
        for t in range(j + 1): tail[t] = tail.get(t, 0) + pr
    return E, tail
print("B1")
random.seed(1); cases = 0; worstE = Fr(0)
for trial in range(400):
    B = random.randint(2, 5); nb = random.randint(1, 4)
    allv = [(b, p) for b in range(nb) for p in range(B)]
    d = random.randint(1, min(len(allv), 7))
    vars_ = random.sample(allv, d)
    E, tail = check_monomial(B, vars_)
    assert E <= 1
    for t, p in tail.items(): assert p <= Fr(2, B) ** t
    worstE = max(worstE, E); cases += 1
print(f"  {cases} random monomials (B <= 5, up to 4 bundles, repeated bundles included): E[1_surv (B/2)^j] <= 1 "
      f"(largest {worstE}), and Pr[survive, j >= t] <= (2/B)^t for every t")

print("B2")
B, nb = 3, 2; ok = True
for free in itertools.product(range(B), repeat=nb):
    for frozen in itertools.product((0, 1), repeat=nb * (B - 1)):
        seen = {}
        for z in itertools.product((0, 1), repeat=nb):
            x = []; it = iter(frozen)
            for b in range(nb):
                x.append([z[b] if p == free[b] else next(it) for p in range(B)])
            par = tuple(sum(row) & 1 for row in x)
            seen[par] = seen.get(par, 0) + 1
            const = tuple((sum(row) - row[free[b]]) & 1 for b, row in enumerate(x))
            assert par == tuple(zb ^ c for zb, c in zip(z, const))
        ok &= len(seen) == 2 ** nb and set(seen.values()) == {1}
print(f"  B = {B}, {nb} bundles, all restrictions: parity = free bit + constant, and the map free bits -> parities is a bijection: {ok}")

print("B3")
best = max((Fr(b, 100) * Fr(100 - b, 100), b) for b in range(0, 101))
print(f"  max beta*c on beta + c = 1 (grid 0.01): {best[0]} at beta = {best[1] / 100}")
for logn in (64, 256, 1024):
    vals = [((logn - r) * (r + 1), r) for r in range(0, logn + 1)]
    m = max(vals)
    print(f"  log2 n = {logn}: max of (log n - r)(r + 1) is {m[0]} at r = {m[1]}; (log n)^2/4 = {logn * logn // 4}")

print("B4")
for r in (4, 8, 16):
    for ratio in (Fr(1, 4), Fr(1, 2), 1, 2, 4):
        B = 64; v = int(ratio * (r + 1) * B)
        p = Fr(1, B)
        pr = 1 - sum(comb(v, i) * p ** i * (1 - p) ** (v - i) for i in range(r + 1))
        print(f"  r = {r:2d}, B = {B}, v = {v:5d} (expected live {float(v * p):6.2f}, r+1 = {r + 1}): "
              f"Pr[some monomial of e_(r+1) fully live] = {float(pr):.4f}; monomials C(v, r+1) ~ 2^{comb(v, r + 1).bit_length() - 1}, "
              f"(B/2)^(r+1) = 2^{(r + 1) * 5}")
