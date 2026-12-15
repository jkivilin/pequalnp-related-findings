#!/usr/bin/env python3
"""Exact algebraic decision for a 5x5 PATTERN (cells E / K / edge labels):
do nonzero rational constants on the K cells exist such that all five star
restrictions vanish identically?

The K cells get indeterminates k0, k1, ...; for each star v and each
monomial m in the star's four variables, the coefficient F^v_m(k) is a
polynomial in the k's (multilinear).  The star conditions are F^v_m = 0 for
all v, m.  Nonzero constants: Rabinowitsch variable z with z*prod(k) = 1.
Groebner basis {1} over QQ  =>  no complex (hence no rational) solution:
the pattern is excluded exactly.

Usage (library): star_equations(pat), decide(pat) -> (excluded, info)
"""
import itertools
import sys

import sympy as sp

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck  # noqa: E402

E_, K_ = 0, 1


def star_equations(pat, stars=range(5)):
    n = len(pat)
    kc = [(r, c) for r in range(n) for c in range(n) if pat[r][c] == K_]
    ks = sp.symbols("k0:%d" % len(kc)) if kc else ()
    kidx = {cell: i for i, cell in enumerate(kc)}
    eqs = []
    for v in stars:
        sv = set(2 + k for k in ck.STARS[v])
        coeffs = {}
        for p in itertools.permutations(range(n)):
            labs = [pat[r][p[r]] for r in range(n)]
            if not all(l == K_ or l in sv for l in labs):
                continue
            term = sp.Integer(ck.perm_sign(p))
            for r in range(n):
                if pat[r][p[r]] == K_:
                    term *= ks[kidx[(r, p[r])]]
            key = tuple(sorted(l for l in labs if l != K_))
            coeffs[key] = coeffs.get(key, 0) + term
        for key, f in coeffs.items():
            f = sp.expand(f)
            if f != 0:
                eqs.append((v, key, f))
    return ks, kc, eqs


def decide(pat):
    ks, kc, eqs = star_equations(pat)
    polys = [f for (_, _, f) in eqs]
    if any(f.is_number and f != 0 for f in polys):
        return True, "nonzero integer coefficient"
    z = sp.Symbol("z")
    gens = list(ks) + [z]
    prodk = sp.Mul(*ks) if ks else sp.Integer(1)
    G = sp.groebner(polys + [z * prodk - 1], *gens, order="grevlex", domain="QQ")
    if list(G.exprs) == [1]:
        return True, "Groebner basis {1} (%d equations, %d constants)" % (len(polys), len(ks))
    return False, G


def formal_dead_sets(pat):
    """Good sets T for which every monomial supported exactly on T has a
    coefficient that is identically zero as a polynomial in the constants
    (constants treated as independent indeterminates)."""
    n = len(pat)
    kc = [(r, c) for r in range(n) for c in range(n) if pat[r][c] == K_]
    ks = sp.symbols("k0:%d" % len(kc)) if kc else ()
    kidx = {cell: i for i, cell in enumerate(kc)}
    dead = []
    for T in ck.MATCHINGS + ck.TRIANGLES:
        tl = set(2 + k for k in T)
        coeffs = {}
        for p in itertools.permutations(range(n)):
            labs = [pat[r][p[r]] for r in range(n)]
            if not all(l == K_ or l in tl for l in labs):
                continue
            if set(l for l in labs if l != K_) != tl:
                continue
            term = sp.Integer(ck.perm_sign(p))
            for r in range(n):
                if pat[r][p[r]] == K_:
                    term *= ks[kidx[(r, p[r])]]
            key = tuple(sorted(l for l in labs if l != K_))
            coeffs[key] = coeffs.get(key, 0) + term
        if all(sp.expand(f) == 0 for f in coeffs.values()):
            dead.append(T)
    return dead
