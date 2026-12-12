#!/usr/bin/env python3
"""Checks for project 135 (numerical where complex numbers are involved, tolerance 1e-9;
the combinatorial identities are exact up to that).

P1.  Mass induction.  Random adaptive trees on r bits whose nodes test one linear equation
     mod 2 or mod 3 (both kinds in the same tree) and whose leaves output a sign.  The tree's
     sign function is expanded into characters prod_i u_i^(x_i), u_i sixth roots of unity, by
     the rule of the post (pass: average of p phases; fail: 1 minus that).  Checked: the
     expansion reproduces the function at every point and its total mass is at most 3^depth.
P2.  Degree-one mixed phases against majority: c_L = max over unary sixth-root factors of
     |E (-1)^Maj_L(x) prod u_i^(x_i)|, L odd.  (So a product of a Z_2 and a Z_3 character has
     correlation at most c_L^k with an XOR of k majorities on L bits.)
P3.  The sign of one MOD3 test on s bits, g = 1 - 2[x_1 + ... + x_s = 0 mod 3]: its largest
     correlation rho(s) with such a character, and the mass 5/3 of its direct expansion.  The
     XOR of M tests on disjoint blocks then needs mass at least rho(s)^-M in this dictionary."""
import cmath, itertools, random
from math import comb
Z6 = [cmath.exp(2j * cmath.pi * e / 6) for e in range(6)]

def expand_test(r, mod, coef, rhs):
    """indicator of sum coef_i x_i = rhs (mod `mod`) as {exponent vector mod 6: coefficient}"""
    out = {}
    step = 6 // mod
    for lam in range(mod):
        key = tuple((lam * c * step) % 6 for c in coef)
        out[key] = out.get(key, 0) + Z6[(-lam * rhs * step) % 6] / mod
    return out
def mul(a, b):
    out = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple((x + y) % 6 for x, y in zip(ka, kb)); out[k] = out.get(k, 0) + va * vb
    return out
def add(a, b, s=1):
    out = dict(a)
    for k, v in b.items(): out[k] = out.get(k, 0) + s * v
    return out
def rand_tree(r, depth):
    if depth == 0: return ("leaf", random.choice((1, -1)))
    mod = random.choice((2, 3))
    return ("node", mod, [random.randrange(mod) for _ in range(r)], random.randrange(mod),
            rand_tree(r, depth - 1), rand_tree(r, depth - 1))
def evalt(t, x):
    while t[0] == "node":
        _, mod, coef, rhs, a, b = t
        t = a if sum(c * xi for c, xi in zip(coef, x)) % mod == rhs else b
    return t[1]
def expand(t, r):
    """returns (expansion, mass bound actually paid)"""
    if t[0] == "leaf": return {tuple([0] * r): t[1]}, 1.0
    _, mod, coef, rhs, a, b = t
    ind = expand_test(r, mod, coef, rhs); one = {tuple([0] * r): 1}
    ea, ma = expand(a, r); eb, mb = expand(b, r)
    return add(mul(ind, ea), mul(add(one, ind, -1), eb)), ma + 2 * mb

random.seed(1); worst = 0.0; cases = 0
for trial in range(120):
    r = random.randint(2, 5); depth = random.randint(1, 4)
    t = rand_tree(r, depth); e, paid = expand(t, r)
    for x in itertools.product((0, 1), repeat=r):
        v = sum(c * Z6[sum(k * xi for k, xi in zip(key, x)) % 6] for key, c in e.items())
        assert abs(v - evalt(t, x)) < 1e-9
    mass = sum(abs(c) for c in e.values())
    assert mass <= paid + 1e-9 <= 3 ** depth + 1e-9
    worst = max(worst, mass / 3 ** depth); cases += 1
print(f"P1: {cases} random mixed trees (depth <= 4): expansion exact at every point; mass <= 3^depth (largest ratio {worst:.3f})")

def esym(us):
    e = [1]
    for u in us:
        e = [(e[i] if i < len(e) else 0) + (e[i - 1] * u if i >= 1 else 0) for i in range(len(e) + 1)]
    return e
print("P2")
for L in (3, 5, 7, 9, 11, 13):
    m = L // 2; best = 0; arg = None
    for cnt in itertools.combinations_with_replacement(range(6), L):
        e = esym([Z6[c] for c in cnt])
        val = abs(sum(e[j] for j in range(m + 1)) - sum(e[j] for j in range(m + 1, L + 1))) / 2 ** L
        if val > best + 1e-12: best = val; arg = cnt
    print(f"  L = {L:2d}: c_L = {best:.6f}  (attained at exponents {arg}); binomial(L-1,(L-1)/2)/2^(L-1) = {comb(L - 1, m) / 2 ** (L - 1):.6f}")
print("P3")
for s in (2, 3, 4, 6, 8, 10, 12):
    best = 0; arg = None
    for cnt in itertools.combinations_with_replacement(range(6), s):
        e = esym([Z6[c] for c in cnt])
        val = abs(sum(e[j] * (-1 if j % 3 == 0 else 1) for j in range(s + 1))) / 2 ** s
        if val > best + 1e-12: best = val; arg = cnt
    print(f"  s = {s:2d}: rho(s) = {best:.6f} (exponents {arg}); mass of the direct expansion 5/3; so mass >= {1 / best:.4f}^M")
