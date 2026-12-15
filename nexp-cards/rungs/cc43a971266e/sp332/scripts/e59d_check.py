#!/usr/bin/env python3
"""e59d (3-colourability as a determinant), n = 5, from a cc43 matrix.

On 5 vertices with missing-edge set Y: the graph has a K4 on V - {v} iff
Y lies inside the star of v.  So a matrix N(y) whose star restrictions vanish
identically and with det N(1_Y) != 0 for every Y not inside a star gives
det N(1 - x) != 0  <=>  graph x is 3-colourable (checked directly below).
N(1 - x) = J - X with X the edge-bit cells; with J = U V (rank r),
det [[X, U], [V, I_r]] = det(X - J) = (-1)^m det N(1 - x), a matrix of size
m + r whose cells are edge bits or constants.

Usage: python3 e59d_check.py N.json [out.json]"""
import itertools, json, sys
from fractions import Fraction
import sympy
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck


def det_frac(A):
    A = [[Fraction(x) for x in row] for row in A]
    n, d = len(A), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d


def three_colourable(edges):
    return any(all(col[i] != col[j] for (i, j) in edges)
               for col in itertools.product(range(3), repeat=5))


def evaluate(M, val):
    return [[val[c] if isinstance(c, str) else c for c in row] for row in M]


def main():
    N = [[c if isinstance(c, str) and c.startswith("w") else Fraction(c) for c in row]
         for row in json.load(open(sys.argv[1]))]
    m = len(N)
    names = ["w%d%d" % e for e in ck.EDGES]
    J = sympy.Matrix([[1 if isinstance(c, str) else sympy.Rational(c.numerator, c.denominator)
                       for c in row] for row in N])
    r = J.rank()
    R, piv = J.rref()
    U, V = J[:, list(piv)], R[:r, :]
    assert U * V == J
    big = [[None] * (m + r) for _ in range(m + r)]
    for i in range(m):
        for j in range(m):
            big[i][j] = "x" + N[i][j][1:] if isinstance(N[i][j], str) else 0
        for k in range(r):
            big[i][m + k] = U[i, k]
    for k in range(r):
        for j in range(m):
            big[m + k][j] = V[k, j]
        for l in range(r):
            big[m + k][m + l] = 1 if k == l else 0
    big = [[c if isinstance(c, str) else Fraction(int(sympy.fraction(c)[0]), int(sympy.fraction(c)[1]))
            for c in row] for row in big]
    bad_n = bad_b = bad_s = 0
    for mask in range(1 << 10):
        present = [e for k, e in enumerate(ck.EDGES) if mask >> k & 1]
        col3 = three_colourable(present)
        missing = {k for k in range(10) if not mask >> k & 1}
        assert col3 == (not any(missing <= ck.STARS[v] for v in ck.POINTS))
        x = {"x%d%d" % e: Fraction(mask >> k & 1) for k, e in enumerate(ck.EDGES)}
        y = {"w%d%d" % e: 1 - x["x%d%d" % e] for e in ck.EDGES}
        dn = det_frac(evaluate(N, y))
        db = det_frac(evaluate(big, x))
        bad_n += (dn != 0) != col3
        bad_b += (db != 0) != col3
        bad_s += db != (-1) ** m * dn
        if mask % 97 == 0:
            ds = sympy.Matrix(evaluate(big, {k: sympy.Rational(int(v)) for k, v in x.items()})).det()
            bad_s += sympy.Rational(db.numerator, db.denominator) != ds
    print("N: %dx%d, rank J = %d, big matrix %dx%d" % (m, m, r, m + r, m + r))
    print("1024 graphs: det N(1-x) wrong on %d, det big wrong on %d, identity/sympy mismatches %d"
          % (bad_n, bad_b, bad_s))
    for row in big:
        print("  [" + ", ".join("%4s" % (c if isinstance(c, str) else str(c)) for c in row) + "]")
    if len(sys.argv) > 2 and bad_b == 0:
        json.dump([[c if isinstance(c, str) else str(c) for c in row] for row in big],
                  open(sys.argv[2], "w"))


main()
