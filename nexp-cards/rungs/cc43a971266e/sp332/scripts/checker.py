#!/usr/bin/env python3
"""Exact checker for the star / triangle / 2-matching determinant puzzles.

A matrix is a list of rows; each cell is either a pair (i, j) with i < j
(the variable w_ij of the pair {i, j} of points 0..4) or a rational
constant (int, Fraction, or a string such as "3/2").

det M is expanded over all permutations with exact rational arithmetic
into a dict  monomial -> coefficient,  monomial = exponent tuple over the
10 pair variables.  Zeroing every variable outside a pair set S keeps
exactly the monomials whose support lies in S, so
    det|_S is the zero polynomial  <=>  no monomial has support inside S.
A second, independent check evaluates det|_S at random rational points
(sympy-free Fraction Gaussian elimination); it can only confirm
non-vanishing, never vanishing, and is used as a cross-check.

Usage:  python3 -I checker.py FILE.json   (JSON: list of rows, cells as
        "w01".."w34" or rational strings)
        python3 -I checker.py --selftest
"""
import itertools
import json
import random
import sys
from fractions import Fraction

POINTS = range(5)
EDGES = [(i, j) for i in POINTS for j in POINTS if i < j]
EIDX = {e: k for k, e in enumerate(EDGES)}
STARS = {v: frozenset(EIDX[e] for e in EDGES if v in e) for v in POINTS}
TRIANGLES = [frozenset(EIDX[p] for p in itertools.combinations(t, 2))
             for t in itertools.combinations(POINTS, 3)]
MATCHINGS = [frozenset((EIDX[e], EIDX[f])) for e, f in
             itertools.combinations(EDGES, 2) if not set(e) & set(f)]
assert len(TRIANGLES) == 10 and len(MATCHINGS) == 15


def ename(k):
    i, j = EDGES[k]
    return "w%d%d" % (i, j)


def parse_cell(c):
    if isinstance(c, tuple):
        return ("v", EIDX[tuple(sorted(c))])
    if isinstance(c, str) and c.startswith("w"):
        i, j = int(c[1]), int(c[2])
        return ("v", EIDX[(min(i, j), max(i, j))])
    return ("c", Fraction(c))


def perm_sign(p):
    s, seen = 1, [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                L += 1
            if L % 2 == 0:
                s = -s
    return s


def det_poly(M):
    """Exact det of a matrix of parsed cells as {exponent tuple: Fraction}."""
    n = len(M)
    poly = {}
    for p in itertools.permutations(range(n)):
        coef = Fraction(perm_sign(p))
        expo = [0] * 10
        for r in range(n):
            kind, val = M[r][p[r]]
            if kind == "c":
                if val == 0:
                    coef = 0
                    break
                coef *= val
            else:
                expo[val] += 1
        if coef == 0:
            continue
        key = tuple(expo)
        poly[key] = poly.get(key, 0) + coef
    return {k: v for k, v in poly.items() if v != 0}


def support(mono):
    return frozenset(k for k, a in enumerate(mono) if a)


def restricted_nonzero(poly, S):
    return any(support(m) <= S for m in poly)


def det_numeric(M, vals):
    n = len(M)
    A = [[(vals[c[1]] if c[0] == "v" else c[1]) for c in row] for row in M]
    A = [[Fraction(x) for x in row] for row in A]
    d = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            d = -d
        d *= A[col][col]
        for r in range(col + 1, n):
            f = A[r][col] / A[col][col]
            if f:
                A[r] = [a - f * b for a, b in zip(A[r], A[col])]
    return d


def check(M, rng=None, trials=3, verbose=True):
    """Return (ok, report lines). M: matrix of parsed cells."""
    rng = rng or random.Random(1)
    poly = det_poly(M)
    lines, ok = [], True
    for v in POINTS:
        nz = restricted_nonzero(poly, STARS[v])
        bad = [m for m in poly if support(m) <= STARS[v]]
        if nz:
            ok = False
            lines.append("star %d: NONZERO (e.g. %s)" % (v, fmt_mono(bad[0], poly[bad[0]])))
        else:
            lines.append("star %d: zero" % v)
    for name, fam in (("matching", MATCHINGS), ("triangle", TRIANGLES)):
        for S in fam:
            nz = restricted_nonzero(poly, S)
            tag = "{" + ",".join(ename(k) for k in sorted(S)) + "}"
            if not nz:
                ok = False
                lines.append("%s %s: ZERO" % (name, tag))
                continue
            # cross-check: some random point with det != 0
            hit = None
            for _ in range(trials * 10):
                vals = [Fraction(rng.randint(-9, 9)) if k in S else Fraction(0)
                        for k in range(10)]
                if det_numeric(M, vals) != 0:
                    hit = vals
                    break
            if hit is None:
                ok = False
                lines.append("%s %s: monomial present but no numeric witness (BUG?)" % (name, tag))
            else:
                lines.append("%s %s: nonzero" % (name, tag))
    if verbose:
        print("\n".join(lines))
        print("RESULT:", "PASS (all 30 conditions)" if ok else "FAIL")
    return ok, lines, poly


def fmt_mono(m, c):
    s = "*".join("%s^%d" % (ename(k), a) if a > 1 else ename(k)
                 for k, a in enumerate(m) if a)
    return "%s*%s" % (c, s or "1")


def parse_matrix(rows):
    return [[parse_cell(c) for c in row] for row in rows]


def r6_matrix():
    """despotak's symmetric zero-diagonal K5 matrix."""
    return [[0 if i == j else "w%d%d" % (min(i, j), max(i, j)) for j in POINTS]
            for i in POINTS]


def selftest():
    print("== R6 (symmetric zero-diagonal, despotak) ==")
    ok, lines, poly = check(parse_matrix(r6_matrix()))
    assert not ok
    zt = [l for l in lines if l.startswith("triangle") and l.endswith("ZERO")]
    zm = [l for l in lines if l.startswith("matching") and l.endswith("ZERO")]
    zs = [l for l in lines if l.startswith("star") and l.endswith("zero")]
    print("R6 summary: stars zero %d/5, triangles ZERO %d/10, matchings ZERO %d/15"
          % (len(zs), len(zt), len(zm)))
    assert len(zt) == 10 and len(zm) == 15 and len(zs) == 5
    print("== R4 family [[W,1],[1^T,g]] (H12838), all alpha,b,g in {0,1,-1} ==")
    passed = 0
    for alpha, b, g in itertools.product((0, 1, -1), repeat=3):
        rows = [[(alpha if i == j else "w%d%d" % (min(i, j), max(i, j))) for j in POINTS] + [b]
                for i in POINTS]
        rows.append([b] * 5 + [g])
        ok, _, _ = check(parse_matrix(rows), verbose=False)
        passed += ok
    print("R4 family: %d of 27 pass" % passed)
    assert passed == 0
    print("== planted toy: 1 point-pair problem sanity ==")
    # det [[w01, 1],[1, w23]] = w01 w23 - 1 : constant term present -> star 0 fails
    toy = parse_matrix([["w01", 1, 0, 0, 0], [1, "w23", 0, 0, 0], [0, 0, 1, 0, 0],
                        [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]])
    poly = det_poly(toy)
    assert poly == {tuple(1 if k in (EIDX[(0, 1)], EIDX[(2, 3)]) else 0 for k in range(10)): 1,
                    tuple([0] * 10): -1}, poly
    print("toy det = w01*w23 - 1 : OK")
    # planted 10x10 solution? not needed; known-positive planted instance:
    # 7x7 bordered symmetric [[W, B],[B^T, 0]] with B rows generic in Q^2
    B = [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3)]
    rows = [[(0 if i == j else "w%d%d" % (min(i, j), max(i, j))) for j in POINTS] + list(B[i])
            for i in POINTS]
    rows += [[B[i][0] for i in POINTS] + [0, 0], [B[i][1] for i in POINTS] + [0, 0]]
    ok, _, _ = check(parse_matrix(rows), verbose=False)
    print("planted positive (7x7 bordered symmetric, B generic):", "PASS" if ok else "FAIL")
    assert ok
    print("SELFTEST OK")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--selftest":
        selftest()
    else:
        rows = json.load(open(sys.argv[1]))
        ok, _, poly = check(parse_matrix(rows))
        sys.exit(0 if ok else 1)
