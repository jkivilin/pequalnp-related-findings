#!/usr/bin/env python3
"""Project 210 (post 20349291): checks for the partial converse and for the endpoint correction to the 207 bound.

Q1  Degree: the indicator of a coset of a coordinate subspace of dimension m in F_2^r times a polynomial of degree <= w in
    the m free coordinates has ambient degree <= r - m + w (exact ANF, small r).
Q2  Rank on hits: for the polynomials of degree <= w on F_2^m and random and structured E: rank of evaluation on E is
    >= |E| * Delta / 2^m, Delta = sum_{j<=w} C(m, j) (exact, m = 5, 6, 7).  Translates of an information set are information sets.
Q3  Numbers: Delta/2^(3n) for w = 2n; from which n the completeness bound (2/3) Delta/2^(3n) exceeds 15/32.
Q4  Endpoint: truncated fibres {prefix_r(u, a u, ..., a^(g-1) u)} over F_16.  The largest number of whole fibres inside a
    linear subspace of codimension d, by exhaustive search over fibre subsets, against floor((r - d)/t) and g - 1."""
import itertools, random
from math import comb
random.seed(210)

def rank(vs):
    basis = {}; r_ = 0
    for v in vs:
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; r_ += 1; break
    return r_
def anf_degree(tab, nb):
    a = list(tab)
    for i in range(nb):
        for x in range(1 << nb):
            if (x >> i) & 1: a[x] ^= a[x ^ (1 << i)]
    return max((bin(x).count("1") for x in range(1 << nb) if a[x]), default=-1)

print("Q1")
cnt = 0
for trial in range(200):
    r = random.randint(5, 9); m = random.randint(1, r - 1); w = random.randint(0, m); coords = random.sample(range(r), m); fixed = [c for c in range(r) if c not in coords]
    base = random.randrange(1 << r); monos = [s for s in range(1 << m) if bin(s).count("1") <= w and random.random() < 0.5] or [0]
    tab = []
    for x in range(1 << r):
        if any(((x ^ base) >> c) & 1 for c in fixed): tab.append(0); continue
        y = sum((((x ^ base) >> c) & 1) << i for i, c in enumerate(coords)); tab.append(sum(1 for s in monos if y & s == s) & 1)
    dg = anf_degree(tab, r); assert dg <= r - m + w; cnt += 1
print(f"  {cnt} random cases, r = 5..9: degree of (coset indicator) x (degree <= w polynomial on the coset) <= r - m + w")

print("Q2")
cnt = 0; minratio = 9.0
for m, w in ((5, 3), (6, 4), (6, 2), (7, 4), (7, 2)):
    monos = [s for s in range(1 << m) if bin(s).count("1") <= w]; Delta = len(monos); assert Delta == sum(comb(m, j) for j in range(w + 1))
    evalvec = [sum(1 << i for i, s in enumerate(monos) if x & s == s) for x in range(1 << m)]       # functional at point x
    # an information set and its translates
    info = []; basis_rank = 0
    for x in range(1 << m):
        if rank([evalvec[y] for y in info] + [evalvec[x]]) > basis_rank: info.append(x); basis_rank += 1
    assert len(info) == Delta
    for v in random.sample(range(1 << m), 8): assert rank([evalvec[y ^ v] for y in info]) == Delta
    for trial in range(120):
        kind = random.random()
        if kind < 0.5: E = [x for x in range(1 << m) if random.random() < random.choice((0.1, 0.3, 0.6, 0.9))]
        elif kind < 0.8:                                             # union of random flats
            E = set()
            for _ in range(random.randint(1, 3)):
                eqs = [(random.randrange(1, 1 << m), random.randint(0, 1)) for _ in range(random.randint(1, 3))]
                E |= {x for x in range(1 << m) if all((bin(x & e).count("1") & 1) == b for e, b in eqs)}
            E = sorted(E)
        else: E = [x for x in range(1 << m) if bin(x).count("1") <= random.randint(0, m)]          # Hamming balls
        if not E: continue
        rk = rank([evalvec[x] for x in E]); assert rk * (1 << m) >= len(E) * Delta; minratio = min(minratio, rk * (1 << m) / (len(E) * Delta)); cnt += 1
print(f"  {cnt} sets E (random, unions of flats, Hamming balls; m = 5..7, several degrees): rank on E >= |E| Delta/2^m; smallest rank/(|E| Delta/2^m) = {minratio:.3f}; translates of an information set are information sets")

print("Q3")
for n in (2, 3, 4, 6, 10, 20, 40):
    frac = sum(comb(3 * n, j) for j in range(2 * n + 1)) / 2 ** (3 * n)
    print(f"  n = {n}: Delta/2^(3n) = {frac:.6f} (Chebyshev lower bound {max(0.0, 1 - 3 / n):.3f}); (2/3) Delta/2^(3n) = {2 / 3 * frac:.4f} vs 15/32 = {15 / 32:.4f}: {'ok' if 2 / 3 * frac > 15 / 32 else 'NOT enough'}")

print("Q4")
def mul16(a, b):
    r_ = 0
    for i in range(4):
        if (b >> i) & 1: r_ ^= a << i
    for i in range(7, 3, -1):
        if (r_ >> i) & 1: r_ ^= 0b10011 << (i - 4)
    return r_
t = 4
for (g, r, d) in ((3, 9, 2), (3, 10, 2), (3, 11, 3), (3, 12, 3), (2, 6, 3), (2, 7, 3), (4, 13, 2), (4, 14, 2)):
    def fibre_basis(a):
        vs = []
        for bit in range(t):
            u = 1 << bit; x = 0; p = 1
            for j in range(g):
                x |= mul16(p, u) << (t * j); p = mul16(p, a)
            vs.append(x & ((1 << r) - 1))
        return vs
    fb = {a: fibre_basis(a) for a in range(16)}; best = 0
    for e in range(1, g + 1):
        ok = any(rank([v for a in sub for v in fb[a]]) <= r - d for sub in itertools.combinations(range(16), e))
        if ok: best = e
        else: break
    surv = r - (g - 1) * t
    print(f"  g = {g}, r = {r} ({surv} bits of the last block survive), d = {d}: at most {best} whole fibres fit in a subspace of codimension d; floor((r-d)/t) = {(r - d) // t}; g - 1 = {g - 1}")
    assert best == (r - d) // t
