#!/usr/bin/env python3
"""Numerical check of the refined span bound used by elim3.py.

For one imposed pair (i, j) with X = f_ij and a random solution T, B = T(u_i, u_j, -, -):
  rank B <= dim span(F_E : E in E1) - dim span(F_gcd(E,X) : E in E1),  E1 = {f_ik : row k of B nonzero},
and the same with u_j and E2 = {f_jk}. Also rank B is a multiple of 2X (trace lift).
"""
import sys, os, random
from math import gcd
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf2n import GF, rank  # noqa: E402
from solver import solve  # noqa: E402
from subfield_span import dim_span  # noqa: E402

rng = random.Random(334)
ok = True
tight = better = total = 0
for n in (8, 9, 10, 12, 15, 16):
    F = GF(n)
    divs = [d for d in range(1, n) if n % d == 0]
    for trial in range(6):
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
        f = {}
        for a in range(n):
            for b in range(n):
                if a != b:
                    f[(a, b)] = F.degree(F.mul(u[a], F.inv(u[b])))
        pairs = [p for p in combinations(range(n), 2) if n // f[p] >= 2]
        for (i, j) in rng.sample(pairs, min(4, len(pairs))):
            X = f[(i, j)]
            dim, basis, st = solve(F, u, impose=[(i, j)], local=False)
            if not dim:
                continue
            for rep in range(3):
                T = {}
                for v in basis:
                    if rng.random() < 0.5:
                        for S in v:
                            T[S] = T.get(S, 0) ^ 1
                rows = []
                nz = []
                for k in range(n):
                    r = 0
                    for l in range(n):
                        if len({i, j, k, l}) == 4 and T.get(tuple(sorted((i, j, k, l)))):
                            r |= 1 << l
                    rows.append(r)
                    if r:
                        nz.append(k)
                rk = rank(rows)
                if rk == 0:
                    continue
                total += 1
                E1 = {f[(i, k)] for k in nz}
                E2 = {f[(j, k)] for k in nz}
                b1 = dim_span(E1) - dim_span({gcd(E, X) for E in E1})
                b2 = dim_span(E2) - dim_span({gcd(E, X) for E in E2})
                old = min(dim_span(E1) - 1 - (1 if any(E % X == 0 for E in E1) else 0),
                          dim_span(E2) - 1 - (1 if any(E % X == 0 for E in E2) else 0))
                new = min(b1, b2)
                good = rk <= new and rk % (2 * X) == 0
                if not good:
                    ok = False
                    print(f"  VIOLATION n={n} pair=({i},{j}) X={X} rank={rk} new={new} E1={sorted(E1)} E2={sorted(E2)}")
                tight += (rk == new)
                better += (new < old)
    print(f"n={n}: cumulative nonzero samples {total}, bound tight {tight}, new < old {better}", flush=True)
print("ALL OK" if ok else "FAILURES")
