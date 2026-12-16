#!/usr/bin/env python3
"""Exact solver for the space V(u) of card b9ccbf08171e.

Unknowns: T_S for 4-subsets S of basis indices (T alternating 4-form over F2, T_S = T(u_a..u_d)).
Hypothesis H(u): for each imposed pair i<j, c = u_i/u_j (a generator of F2(u_i/u_j); balance for c
gives balance for the whole field F2[c]) and all basis x = u_k, y = u_l (k < l):
    T(u_i,u_j,c u_k,u_l) = T(u_i,u_j,u_k,c u_l)
i.e. sum_a M[a][k] T{i,j,a,l} + sum_b M[b][l] T{i,j,k,b} = 0, M = matrix of multiplication by c.
Stages:
  local:  for each imposed pair, rank of its own equations in the C(n-2,2) unknowns through {i,j};
          full rank means every unknown containing {i,j} is 0 (exact consequence, no lemma used).
  lemma:  (optional, --lemma) zero every 4-set that fails index>=3 / opposite-ratio exclusion
          (A2 and the exclusion lemma, proved by hand; used only to shrink n = 60 runs).
  global: elimination of all imposed equations restricted to the surviving unknowns.
Returns dim V(u) and, if nonzero, a basis of V(u) (dicts S -> 1).
"""
import sys
import os
import random
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf2n import GF, Coords  # noqa: E402


def key4(a, b, c, d):
    if len({a, b, c, d}) < 4:
        return None
    return tuple(sorted((a, b, c, d)))


class Eliminator:
    def __init__(self):
        self.piv = {}

    def add(self, v):
        while v:
            h = v.bit_length() - 1
            p = self.piv.get(h)
            if p is None:
                self.piv[h] = v
                return True
            v ^= p
        return False

    def rank(self):
        return len(self.piv)

    def nullspace(self, nvars):
        # reduced row echelon form over the pivot (leading) bits, then one kernel vector per free bit
        piv = self.piv
        pivmask = 0
        for h in piv:
            pivmask |= 1 << h
        for h in sorted(piv):
            v = piv[h]
            w = v & ((1 << h) - 1) & pivmask
            while w:
                b = w.bit_length() - 1
                v ^= piv[b]
                w = v & ((1 << b) - 1) & pivmask
            piv[h] = v
        basis = []
        for fb in range(nvars):
            if fb in piv:
                continue
            vec = 1 << fb
            for h, v in piv.items():
                if (v >> fb) & 1:
                    vec |= 1 << h
            basis.append(vec)
        return basis


def pair_data(F, co, u, i, j):
    c = F.mul(u[i], F.inv(u[j]))
    cols = [co(F.mul(c, u[k])) for k in range(F.n)]  # cols[k] bit a = M[a][k]
    return c, cols


def pair_equations(n, i, j, cols, index):
    """yield equations (as int bitmasks over index) for pair (i,j); index maps 4-sets -> bit"""
    for k in range(n):
        for l in range(k + 1, n):
            v = 0
            m = cols[k]
            while m:
                a = (m & -m).bit_length() - 1
                m &= m - 1
                s = key4(i, j, a, l)
                if s is not None:
                    b = index.get(s)
                    if b is not None:
                        v ^= 1 << b
            m = cols[l]
            while m:
                b2 = (m & -m).bit_length() - 1
                m &= m - 1
                s = key4(i, j, k, b2)
                if s is not None:
                    b = index.get(s)
                    if b is not None:
                        v ^= 1 << b
            if v:
                yield v


def solve(F, u, impose=None, local=True, lemma=False, want_basis=True, verbose=False):
    n = F.n
    co = Coords(u, n)
    if impose is None:
        impose = list(combinations(range(n), 2))
    pd = {p: pair_data(F, co, u, *p) for p in impose}
    zero_pairs = set()
    stats = {}
    if local:
        for (i, j) in impose:
            idx = {}
            for a, b in combinations([x for x in range(n) if x not in (i, j)], 2):
                idx[tuple(sorted((i, j, a, b)))] = len(idx)
            el = Eliminator()
            for v in pair_equations(n, i, j, pd[(i, j)][1], idx):
                el.add(v)
                if el.rank() == len(idx):
                    break
            if el.rank() == len(idx):
                zero_pairs.add((i, j))
        stats['local_zero_pairs'] = len(zero_pairs)
    deg = {}
    if lemma:
        for (i, j) in combinations(range(n), 2):
            deg[(i, j)] = F.degree(F.mul(u[i], F.inv(u[j])))
    alive = []
    for S in combinations(range(n), 4):
        ok = True
        for p in combinations(S, 2):
            if p in zero_pairs:
                ok = False
                break
        if ok and lemma:
            d = {p: deg[p] for p in combinations(S, 2)}
            if any(n // x < 3 for x in d.values()):
                ok = False
            else:
                a, b, c, e = S
                for p, q in (((a, b), (c, e)), ((a, c), (b, e)), ((a, e), (b, c))):
                    if d[p] % d[q] == 0 or d[q] % d[p] == 0:
                        ok = False
        if ok:
            alive.append(S)
    stats['alive_unknowns'] = len(alive)
    index = {S: t for t, S in enumerate(alive)}
    el = Eliminator()
    involved = set()
    for S in alive:
        for p in combinations(S, 2):
            involved.add(p)
    for p in impose:
        if p not in involved:
            continue
        for v in pair_equations(n, p[0], p[1], pd[p][1], index):
            el.add(v)
    dim = len(alive) - el.rank()
    stats['dim'] = dim
    basis = []
    if dim and want_basis:
        for vec in el.nullspace(len(alive)):
            T = {}
            m = vec
            while m:
                b = (m & -m).bit_length() - 1
                m &= m - 1
                T[alive[b]] = 1
            basis.append(T)
    return dim, basis, stats


# ---------- independent check: direct multilinear evaluation ----------

def det4_f2(rows):
    """determinant over F2 of a 4x4 0/1 matrix given as list of 4 lists"""
    m = [r[:] for r in rows]
    for c in range(4):
        p = None
        for r in range(c, 4):
            if m[r][c]:
                p = r
                break
        if p is None:
            return 0
        m[c], m[p] = m[p], m[c]
        for r in range(c + 1, 4):
            if m[r][c]:
                m[r] = [x ^ y for x, y in zip(m[r], m[c])]
    return 1


def eval_T(T, coords4):
    """T(x1..x4) = sum_S T_S * det(coordinates of x1..x4 on S); coords4 = 4 coordinate masks"""
    s = 0
    for S, val in T.items():
        if not val:
            continue
        rows = [[(x >> a) & 1 for a in S] for x in coords4]
        s ^= det4_f2(rows)
    return s


def check_H(F, u, T, pairs, trials=40, seed=0):
    """direct test of B(cx,y) = B(x,cy) on random x, y in K and random c in F2[u_i/u_j]"""
    co = Coords(u, F.n)
    rng = random.Random(seed)
    bad = 0
    for (i, j) in pairs:
        r = F.mul(u[i], F.inv(u[j]))
        d = F.degree(r)
        for _ in range(trials):
            # random element of F2[r]: random F2-combination of 1, r, ..., r^(d-1)
            c, p = 0, 1
            for _k in range(d):
                if rng.getrandbits(1):
                    c ^= p
                p = F.mul(p, r)
            x = rng.getrandbits(F.n)
            y = rng.getrandbits(F.n)
            ci, cj = co(u[i]), co(u[j])
            lhs = eval_T(T, [ci, cj, co(F.mul(c, x)), co(y)])
            rhs = eval_T(T, [ci, cj, co(x), co(F.mul(c, y))])
            if lhs != rhs:
                bad += 1
    return bad


def check_alternating_zero_diag(T, n, F, u, trials=20, seed=1):
    co = Coords(u, F.n)
    rng = random.Random(seed)
    for _ in range(trials):
        x, y, z = (rng.getrandbits(F.n) for _ in range(3))
        if eval_T(T, [co(x), co(x), co(y), co(z)]):
            return False
    return True
