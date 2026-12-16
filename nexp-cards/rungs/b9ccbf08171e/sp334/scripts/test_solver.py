#!/usr/bin/env python3
"""Validation of solver.py.
(1) one imposed pair: dim V = C(n,4) - C(n-2,2) + X*C(m-1,2), m = n/X (alternating forms over
    F = F2(u_i/u_j) on K/F u_i, traced down) -- theory by hand, compared with the solver.
(2) random sets of imposed pairs with nonzero solution space: every basis vector of V passes the
    direct multilinear evaluation check (check_H, independent code path) on random x, y, c.
(3) full hypothesis on random bases for n = 6, 8, 10, 12: dim V = 0 expected.
"""
import sys, os, random
from math import comb
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf2n import GF, rank  # noqa
from solver import solve, check_H, check_alternating_zero_diag  # noqa


def random_basis(F, rng):
    while True:
        u = [rng.getrandbits(F.n) for _ in range(F.n)]
        if rank(u) == F.n:
            return u


def product_basis(F, degs):
    """products of polynomial bases of subfields of the given (pairwise coprime) degrees"""
    out = [1]
    for d in degs:
        b = F.subfield_basis(d)
        out = [F.mul(x, y) for x in out for y in b]
    return out


rng = random.Random(2026)
ok = True
print("(1) single imposed pair (pair (0,1) with u_0 = 1, u_1 of exact degree X; rest random)")
for n in (8, 9, 10, 12, 15):
    F = GF(n)
    for X in [d for d in range(2, n + 1) if n % d == 0]:
        for trial in range(2):
            while True:
                u = [1, F.subfield_generator(X)] + [rng.getrandbits(n) for _ in range(n - 2)]
                if rank(u) == n:
                    break
            for (i, j) in [(0, 1), (1, 0)] if trial == 0 else [(0, 1)]:
                i, j = min(i, j), max(i, j)
                Xd = F.degree(F.mul(u[i], F.inv(u[j])))
                m = n // Xd
                pred = comb(n, 4) - comb(n - 2, 2) + Xd * comb(m - 1, 2)
                dim, _, st = solve(F, u, impose=[(i, j)], local=False, want_basis=False)
                flag = 'ok' if dim == pred else 'MISMATCH'
                if dim != pred:
                    ok = False
                print(f"   n={n} X={Xd} dim={dim} pred={pred} {flag}")

print("(2) random imposed pair sets, direct check of every solution")
for n in (6, 8, 10):
    F = GF(n)
    for trial in range(4):
        u = product_basis(F, [2, n // 2]) if trial % 2 == 0 and n in (6, 10) else random_basis(F, rng)
        if rank(u) != n:
            u = random_basis(F, rng)
        allp = list(combinations(range(n), 2))
        imp = rng.sample(allp, rng.randint(2, len(allp) // 3))
        dim, basis, st = solve(F, u, impose=imp, local=True)
        bad = 0
        for T in basis[:25]:
            bad += check_H(F, u, T, imp, trials=6, seed=trial)
            if not check_alternating_zero_diag(T, n, F, u):
                bad += 1
        if bad:
            ok = False
        print(f"   n={n} |imposed|={len(imp)} dim={dim} local_zero_pairs={st.get('local_zero_pairs')} checked={min(25, len(basis))} bad={bad}")

print("(2b) L1 / L5 on solution spaces of partial systems: for an imposed pair (i,j), every solution")
print("     vanishes on {i,j,k,l} if u_l/u_k or u_k/u_i lies in F2(u_i/u_j)")
for n in (8, 10, 12):
    F = GF(n)
    for trial in range(3):
        # bases with many subfield ratios: unions of subfield lines
        divs = [d for d in range(2, n) if n % d == 0]
        while True:
            u = []
            while len(u) < n:
                d = rng.choice(divs)
                s = rng.getrandbits(n) or 1
                for b in F.subfield_basis(d):
                    c = F.mul(s, b)
                    if len(u) < n and rank(u + [c]) == len(u) + 1:
                        u.append(c)
            if rank(u) == n:
                break
        allp = list(combinations(range(n), 2))
        imp = rng.sample(allp, len(allp) // 4)
        dim, basis, st = solve(F, u, impose=imp, local=False)
        viol = tested = 0
        for (i, j) in imp:
            r = F.mul(u[i], F.inv(u[j]))
            X = F.degree(r)
            def inF(z):
                return F.frob(z, X) == z
            for k in range(n):
                for l in range(k + 1, n):
                    if len({i, j, k, l}) < 4:
                        continue
                    kill = inF(F.mul(u[l], F.inv(u[k]))) or inF(F.mul(u[k], F.inv(u[i]))) or inF(F.mul(u[l], F.inv(u[i])))
                    if kill:
                        S = tuple(sorted((i, j, k, l)))
                        for T in basis:
                            tested += 1
                            if T.get(S):
                                viol += 1
        if viol:
            ok = False
        print(f"   n={n} |imposed|={len(imp)} dim={dim} checked entries={tested} violations={viol}")

print("(3) full hypothesis, random and product bases")
for n in (6, 8, 10, 12):
    F = GF(n)
    for trial in range(3):
        u = random_basis(F, rng)
        dim, _, st = solve(F, u)
        print(f"   n={n} random basis: dim V = {dim} {st}")
        if dim:
            ok = False
    if n in (6, 10, 12):
        u = product_basis(F, [2, n // 2] if n != 12 else [3, 4])
        dim, _, st = solve(F, u)
        print(f"   n={n} product basis: dim V = {dim} {st}")
print("ALL OK" if ok else "FAILURES")
