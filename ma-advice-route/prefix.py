#!/usr/bin/env python3
"""Project 160: exact small checks for post 20341128.

E1  2^L > (L + 1)^m for L = 8 m ceil(log2(2m)), m = 2..10^12 (logarithms), and directly for
    small m.
E2  Vandermonde in characteristic two: in GF(16) no set U of N distinct elements,
    N = 2, 4, 6, has all power sums sum_{x in U} x^e = 0 for e = 0..N-1 (exhaustive).  On a
    toy instance, equal integer sums over all test bits, a constant and the bits of the
    first K powers force |A| > K/2.
E3  The bookkeeping on random runs of the split/merge process (random D on r = 10 bits,
    random merges of disjoint equal-size sets of equal-weight atoms): the entropy rises by
    exactly 1 per split and falls by exactly 2W per merge; the value changes by exactly
    -W (E_A F - E_B F) per merge and not at all per split; sum W <= r/2.  Exact rationals.
E4  The monomial example: A = even, B = odd strings of length i; all monomial counts of
    degree < i agree; D(xv) = [x even] or [v in a third] has density 2/3 and gap 2/3; the
    test x -> D(x v0) separates A from B for every v0 outside the third.
E5  Converse arithmetic: 2/M <= 1/(2r) < 4/(3r) for M >= 4r."""
import itertools, math, random
from fractions import Fraction as Fr
random.seed(160)

print("E1")
ok = True
for m in list(range(2, 2000)) + [10 ** e for e in range(4, 13)]:
    L = 8 * m * math.ceil(math.log2(2 * m)); ok &= L > m * math.log2(L + 1)
for m in (2, 3, 5):
    L = 8 * m * math.ceil(math.log2(2 * m)); assert 2 ** L > (L + 1) ** m
print(f"  L > m log2(L + 1) for m = 2..1999 and 10^4..10^12: {ok}; e.g. m = 10^6: L = {8 * 10 ** 6 * 21}, m log2(L + 1) = {10 ** 6 * math.log2(8 * 10 ** 6 * 21 + 1):.3e}")

print("E2")
def gmul(a, b):                      # GF(16), x^4 + x + 1
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a & 16: a ^= 0b10011
    return r
def gpow(a, e):
    r = 1
    for _ in range(e): r = gmul(r, a)
    return r
cnt = 0
for N in (2, 4, 6):
    for U in itertools.combinations(range(16), N):
        sums = [0] * N
        for x in U:
            for e in range(N): sums[e] ^= gpow(x, e)
        assert any(sums); cnt += 1
print(f"  GF(16): {cnt} sets of 2, 4 or 6 distinct elements, none with all of the first N power sums zero")
r, i, K = 4, 4, 8; atoms = list(range(16)); best = None
vec = lambda x: [1] + [(gpow(x, e) >> b) & 1 for e in range(K) for b in range(4)]
V = {x: vec(x) for x in atoms}
for size in range(1, 8):
    found = False
    for A in itertools.combinations(atoms, size):
        sa = [sum(c) for c in zip(*[V[x] for x in A])]
        rest = [x for x in atoms if x not in A]
        for B in itertools.combinations(rest, size):
            if B < A: continue
            if [sum(c) for c in zip(*[V[x] for x in B])] == sa: found = True; break
        if found: break
    if found: best = size; break
print(f"  toy (16 atoms, constant and the bits of the first K = {K} powers): smallest disjoint pair with equal coordinate sums among sizes 1..7: {best} (none of size <= K/2 = {K // 2}, as the argument requires)")
assert best is None or best > K // 2

print("E3")
runs = 0; maxW = Fr(0)
for trial in range(200):
    r = 10; D = [random.random() < 0.7 for _ in range(1 << r)]
    def F(x, depth):                          # density of D below the prefix x of length depth
        lo = x << (r - depth); return Fr(sum(D[lo:lo + (1 << (r - depth))]), 1 << (r - depth))
    atoms = {0: Fr(1)}; psi = Fr(0); sumW = Fr(0); phi = F(0, 0); loss_total = Fr(0)
    def entropy(at): return sum(w * (w.denominator.bit_length() - 1) for w in at.values())   # weights are 2^-e (up to doubling)
    for depth in range(1, r + 1):
        new = {}
        for x, w in atoms.items(): new[2 * x] = w / 2; new[2 * x + 1] = w / 2
        e_before = entropy(atoms); atoms = new
        assert entropy(atoms) == e_before + 1
        assert sum(w * F(x, depth) for x, w in atoms.items()) == phi
        for _ in range(random.randint(0, 3)):
            levels = {}
            for x, w in atoms.items(): levels.setdefault(w, []).append(x)
            cand = [(w, xs) for w, xs in levels.items() if len(xs) >= 2]
            if not cand: break
            w, xs = random.choice(cand); k = random.randint(1, len(xs) // 2); random.shuffle(xs)
            A, B = xs[:k], xs[k:2 * k]; W = k * w
            e0 = entropy(atoms); gap = sum(F(x, depth) for x in A) / k - sum(F(x, depth) for x in B) / k
            for x in A: del atoms[x]
            for x in B: atoms[x] = 2 * w
            assert entropy(atoms) == e0 - 2 * W
            phi2 = sum(wt * F(x, depth) for x, wt in atoms.items()); assert phi2 == phi - W * gap
            loss_total += W * gap; phi = phi2; sumW += W
        assert sum(atoms.values()) == 1
    assert sumW <= Fr(r, 2) and entropy(atoms) == r - 2 * sumW >= 0
    assert phi == F(0, 0) - loss_total
    maxW = max(maxW, sumW); runs += 1
print(f"  {runs} random runs (r = 10): entropy +1 per split and -2W per merge, value unchanged by splits and changed by -W gap per merge, sum W <= r/2 (largest {float(maxW):.2f})")

print("E4")
for i, rs in ((4, 3), (6, 4)):
    A = [x for x in range(1 << i) if bin(x).count("1") % 2 == 0]; B = [x for x in range(1 << i) if bin(x).count("1") % 2 == 1]
    agree = all(sum(1 for x in A if x & S == S) == sum(1 for x in B if x & S == S) for S in range(1 << i) if bin(S).count("1") < i)
    third = set(range(-(-(1 << rs) // 3)))
    Dv = lambda x, v: (bin(x).count("1") % 2 == 0) or (v in third)
    dens = Fr(sum(Dv(x, v) for x in range(1 << i) for v in range(1 << rs)), 1 << (i + rs))
    gap = Fr(sum(Dv(x, v) for x in A for v in range(1 << rs)), len(A) << rs) - Fr(sum(Dv(x, v) for x in B for v in range(1 << rs)), len(B) << rs)
    sep = all(sum(Dv(x, v0) for x in A) != sum(Dv(x, v0) for x in B) for v0 in range(1 << rs) if v0 not in third)
    print(f"  i = {i}, suffix length {rs}: all monomial counts of degree < i agree: {agree}; density {dens} >= 2/3: {dens >= Fr(2, 3)}, gap {gap} >= 4/(3r) = {Fr(4, 3 * (i + rs))}: {gap >= Fr(4, 3 * (i + rs))}; the test x -> D(x v0) separates for every v0 outside the third: {sep}")
print("E5")
for r in (10, 10 ** 6):
    M = 4 * r; print(f"  r = {r}: 2/M = {2 / M:.3e} <= 1/(2r) = {1 / (2 * r):.3e} < 4/(3r) = {4 / (3 * r):.3e}")
