"""Bjoerner-Goresky-MacPherson invariants and product of valences for Boolean functions of n <= 4 inputs.

gamma(f): total rational Betti number of Z(f) = union of the strata Z_x = {z in R^n : z_i != 0 iff x_i = 1}
          over the nonzero x with f(x) = 1 (their (4.1)). Two independent computations:
  A. Z(f) is a union of open cells (sign vectors) of the coordinate arrangement, hence homotopy equivalent
     to the order complex of the poset of nonzero sign vectors s with f(supp s) = 1 (s <= t iff s is t with
     some coordinates zeroed). Ranks over Q, computed mod two large primes (reported if they differ).
  B. their Theorem 4.3: gamma(f) = sum over J subset [n] of b_*(Sigma(f), Sigma(f) cap d_J Delta), where
     Sigma(f) is the order complex of {x != 0 : f(x) = 1} and a chain lies in d_J Delta iff its top element
     misses some j in J. Exact ranks over Q (fractions).
PV: for a De Morgan formula (AND/OR of fan-in 2, literals at the leaves, NOT free) a_i = number of leaves
    on variable i; PV = product of the a_i. F[v] = set of functions with a formula of leaf vector exactly v.
    Computed for all v with sum <= LMAX. For f depending on all n variables, PV_LMAX(f) = min product over
    v >= 1 with sum <= LMAX; any vector of larger sum (all a_i >= 1) has product >= LMAX - n + 2, so
    PV(f) >= min(PV_LMAX(f), LMAX - n + 2), with equality when PV_LMAX(f) <= LMAX - n + 2.

Usage: bgm.py N LMAX OUT.json
"""
import itertools
import json
import sys
from fractions import Fraction

import numpy as np


def rank_q(rows, ncols):
    """Exact rank over Q of a sparse integer matrix given as a list of {col: value} rows."""
    piv = {}
    r = 0
    for row in rows:
        row = {c: Fraction(v) for c, v in row.items()}
        while row:
            c = min(row)
            if c in piv:
                p = piv[c]
                f = row[c] / p[c]
                for k, v in p.items():
                    nv = row.get(k, 0) - f * v
                    if nv == 0:
                        row.pop(k, None)
                    else:
                        row[k] = nv
            else:
                piv[c] = row
                r += 1
                break
    return r


def rank_mod(rows, p):
    piv = {}
    r = 0
    for row in rows:
        row = {c: v % p for c, v in row.items() if v % p}
        while row:
            c = min(row)
            if c in piv:
                q = piv[c]
                f = row[c] * pow(q[c], p - 2, p) % p
                for k, v in q.items():
                    nv = (row.get(k, 0) - f * v) % p
                    if nv == 0:
                        row.pop(k, None)
                    else:
                        row[k] = nv
            else:
                piv[c] = row
                r += 1
                break
    return r


def chains(elems, less):
    """All nonempty chains of the poset, as tuples increasing in the order, grouped by length."""
    by = [[(e,) for e in elems]]
    while by[-1]:
        nxt = []
        for c in by[-1]:
            for e in elems:
                if less(c[-1], e):
                    nxt.append(c + (e,))
        by.append(nxt)
    return by[:-1] if not by[-1] else by


def betti_sum(elems, less, keep=None, rank=rank_q):
    """Total Betti number of the order complex; with keep(chain) -> bool, of the relative complex whose
    basis is the kept chains (the dropped ones form a subcomplex)."""
    by = chains(elems, less)
    if keep is not None:
        by = [[c for c in level if keep(c)] for level in by]
    total = sum(len(l) for l in by)
    ranks = 0
    for k in range(1, len(by)):
        idx = {c: i for i, c in enumerate(by[k - 1])}
        rows = []
        for c in by[k]:
            row = {}
            for j in range(len(c)):
                face = c[:j] + c[j + 1:]
                if face in idx:
                    row[idx[face]] = (-1) ** j
            rows.append(row)
        ranks += rank(rows, len(by[k - 1]))
    return total - 2 * ranks


def gamma_B(f, n):
    ones = [x for x in range(1, 1 << n) if f >> x & 1]
    less = lambda a, b: a != b and a & b == a
    g = 0
    for J in range(1 << n):
        g += betti_sum(ones, less, keep=lambda c: c[-1] & J == J)
    return g


def gamma_A(f, n):
    elems = []
    for s in itertools.product((0, 1, 2), repeat=n):
        supp = sum(1 << i for i in range(n) if s[i])
        if supp and f >> supp & 1:
            elems.append(s)
    less = lambda a, b: a != b and all(x == 0 or x == y for x, y in zip(a, b))
    r1 = betti_sum(elems, less, rank=lambda rows, m: rank_mod(rows, 2147483647))
    r2 = betti_sum(elems, less, rank=lambda rows, m: rank_mod(rows, 1000000007))
    return r1, r2


def beta(f, n):
    """Their (3.1): sum over v of b_*(Sigma(f), R_v cap Sigma(f)), Sigma(f) the order complex of f^-1(1) in
    B_n (0 and 1 included); a chain lies in R_v iff min & v != 0 or max | v != all-ones."""
    ones = [x for x in range(1 << n) if f >> x & 1]
    less = lambda a, b: a != b and a & b == a
    full = (1 << n) - 1
    return sum(betti_sum(ones, less, keep=lambda c: c[0] & v == 0 and c[-1] | v == full) for v in range(1 << n))


def pv_table(n, lmax):
    R = 1 << n
    NF = 1 << R
    proj = [sum(1 << r for r in range(R) if r >> i & 1) for i in range(n)]
    full = NF - 1
    F = {}
    for i in range(n):
        v = tuple(1 if j == i else 0 for j in range(n))
        a = np.zeros(NF, dtype=bool)
        a[proj[i]] = True
        a[full ^ proj[i]] = True
        F[v] = a
    vecs = lambda L: [v for v in itertools.product(range(L + 1), repeat=n) if sum(v) == L]
    for L in range(2, lmax + 1):
        for v in vecs(L):
            acc = np.zeros(NF, dtype=bool)
            for u in itertools.product(*[range(x + 1) for x in v]):
                w = tuple(a - b for a, b in zip(v, u))
                if sum(u) == 0 or sum(w) == 0 or u > w:
                    continue
                A = np.nonzero(F[u])[0].astype(np.uint32)
                B = np.nonzero(F[w])[0].astype(np.uint32)
                if len(A) == 0 or len(B) == 0:
                    continue
                for lo in range(0, len(A), 2000):
                    blk = A[lo:lo + 2000, None]
                    acc[(blk & B[None, :]).ravel()] = True
                    acc[(blk | B[None, :]).ravel()] = True
            F[v] = acc
        print("leaves", L, "vectors", len(vecs(L)), file=sys.stderr, flush=True)
    return F


def depends_all(f, n):
    R = 1 << n
    return all(any((f >> r & 1) != (f >> (r ^ (1 << i)) & 1) for r in range(R)) for i in range(n))


def main():
    n, lmax, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    R = 1 << n
    NF = 1 << R
    F = pv_table(n, lmax)
    pv = {}
    size = {}
    for v, arr in F.items():
        if min(v) >= 1:
            prod = 1
            for a in v:
                prod *= a
            for f in np.nonzero(arr)[0]:
                f = int(f)
                if f not in pv or prod < pv[f][0]:
                    pv[f] = (prod, v)
        for f in np.nonzero(arr)[0]:
            f = int(f)
            if f not in size or sum(v) < size[f]:
                size[f] = sum(v)
    recs = []
    gcache = {}
    perms = list(itertools.permutations(range(n)))

    def canon(f):
        best = None
        for p in perms:
            g = 0
            for y in range(R):
                x = sum((y >> p[i] & 1) << i for i in range(n))
                g |= (f >> x & 1) << y
            best = g if best is None or g < best else best
        return best

    for f in range(NF):
        if not depends_all(f, n):
            continue
        c = canon(f)
        if c not in gcache:
            gB = gamma_B(c, n)
            gA = gamma_A(c, n)
            gcache[c] = (gB, gA, beta(c, n))
        gB, gA, b = gcache[c]
        recs.append({"f": f, "class": c, "gamma": gB, "gamma_A": list(gA), "beta": b,
                     "pv_lmax": pv.get(f, (None, None))[0], "pv_vec": pv.get(f, (None, None))[1],
                     "leaves_lmax": size.get(f)})
    json.dump({"n": n, "lmax": lmax, "records": recs}, open(out, "w"))
    bad = [r for r in recs if r["gamma"] != r["gamma_A"][0] or r["gamma"] != r["gamma_A"][1]]
    print("n", n, "functions depending on all variables", len(recs), "classes", len(gcache),
          "gamma A/B disagreements", len(bad))
    return 0


if __name__ == "__main__":
    sys.exit(main())
