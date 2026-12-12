#!/usr/bin/env python3
"""Project 206 (post 20348756): exact Hilbert-function checks over GF(2) on small sets.

H1  For random A in {0,1}^n, n <= 8: H_A(t) by linear algebra; |A|^lambda <= F_A <= (1+z)^n for several z; the split
    inequality H_A(t) >= H_large(t) + H_small(t-1) at every coordinate and every t; a^lam + z b^lam >= (a+b)^lam for a >= b.
H2  The information-set inequality sum_i H_(B_i)(t) <= L H_B(t + D) for random B and random families of polynomials of
    degree <= D (B_i = B and {f_i = 1}, L = the largest number of predicates holding at a point of B), every t.
H3  The lemma itself, exhaustively: n = 4, random C, every nonempty subset B; the minimiser of F_B/|B|^beta has density
    >= 2^(-beta h/(beta - lambda)) and sum_i Pr_B[E_i]^beta <= L z^-D for random families.
H4  The numbers of the two applications."""
import itertools, random
from math import log2, ceil
random.seed(206)

def hilbert(points, n):
    """H(t), t = 0..n, of the point set (list of ints) over GF(2)."""
    idx = {p: i for i, p in enumerate(points)}; basis = []; H = []; rank = 0
    masks = sorted(range(1 << n), key=lambda s: bin(s).count("1")); pos = 0
    for t in range(n + 1):
        while pos < len(masks) and bin(masks[pos]).count("1") <= t:
            s = masks[pos]; pos += 1
            if rank == len(points): continue
            v = 0
            for p in points:
                if p & s == s: v |= 1 << idx[p]
            for b in basis: v = min(v, v ^ b)
            if v: basis.append(v); rank += 1
        H.append(rank)
    return H
def Fval(H, size, z, n): return (1 - z) * sum(H[t] * z ** t for t in range(n)) + size * z ** n
def eval_poly(monos, x): return sum(1 for s in monos if x & s == s) & 1
def rand_poly(n, D):
    ms = [s for s in range(1 << n) if bin(s).count("1") <= D]; return [s for s in ms if random.random() < 0.3] or [random.choice(ms)]

print("H1")
cnt = 0
for trial in range(300):
    n = random.randint(3, 8); A = random.sample(range(1 << n), random.randint(1, 1 << n) if n < 8 else random.randint(1, 120)); H = hilbert(A, n)
    assert H[n] == len(A) and all(H[t] <= H[t + 1] for t in range(n))
    for z in (0.01, 1 / 256, 0.1, 0.3, 0.6, 0.9):
        lam = log2(1 + z); F = Fval(H, len(A), z, n); assert len(A) ** lam <= F * (1 + 1e-12) and F <= (1 + z) ** n * (1 + 1e-12)
    for c in range(n):
        A0 = [p for p in A if not (p >> c) & 1]; A1 = [p for p in A if (p >> c) & 1]; big, small = (A0, A1) if len(A0) >= len(A1) else (A1, A0)
        Hb = hilbert(big, n); Hs = hilbert(small, n) if small else [0] * (n + 1)
        assert all(H[t] >= Hb[t] + (Hs[t - 1] if t else 0) for t in range(n + 1))
    cnt += 1
for z in (0.001, 1 / 256, 0.1, 0.5, 0.9, 0.999):
    lam = log2(1 + z)
    for a in range(1, 60):
        for b in range(1, a + 1): assert a ** lam + z * b ** lam >= (a + b) ** lam - 1e-12
print(f"  {cnt} random sets, n = 3..8: |A|^lambda <= F_A <= (1+z)^n for six z; H_A(t) >= H_large(t) + H_small(t-1) for every coordinate and t; a^lam + z b^lam >= (a+b)^lam for all 1 <= b <= a < 60 (equality at a = b)")

print("H2")
cnt = 0; tight = 0
for trial in range(400):
    n = random.randint(3, 6); D = random.randint(1, 2); B = random.sample(range(1 << n), random.randint(2, 1 << n)); HB = hilbert(B, n)
    polys = [rand_poly(n, D) for _ in range(random.randint(1, 8))]; Bis = [[x for x in B if eval_poly(f, x)] for f in polys]
    L = max(sum(1 for Bi in Bis if x in Bi) for x in B)
    if L == 0: continue
    His = [hilbert(Bi, n) if Bi else [0] * (n + 1) for Bi in Bis]
    for t in range(n + 1):
        lhs = sum(Hi[t] for Hi in His); rhs = L * HB[min(t + D, n)]; assert lhs <= rhs; tight += lhs == rhs
    cnt += 1
print(f"  {cnt} random (B, family) cases, n = 3..6, D = 1, 2: sum_i H_(B_i)(t) <= L H_B(t + D) for every t (equality in {tight} (case, t) pairs)")

print("H3")
cnt = 0; worst_ratio = 0.0; worst_dens = 1e9
n = 4
for trial in range(25):
    C = random.sample(range(16), random.randint(6, 11)); h = n - log2(len(C))
    subsets = []
    for mask in range(1, 1 << len(C)):
        Bs = [C[i] for i in range(len(C)) if (mask >> i) & 1]; subsets.append((Bs, hilbert(Bs, n)))
    for z, beta in ((1 / 256, 0.5), (0.1, 0.5), (0.2, 0.7), (0.05, 0.25)):
        lam = log2(1 + z); assert lam < beta
        Bs, HBs = min(subsets, key=lambda sb: Fval(sb[1], len(sb[0]), z, n) / len(sb[0]) ** beta)
        dens = len(Bs) / 16; bound = 2 ** (-beta * h / (beta - lam)); assert dens >= bound * (1 - 1e-12); worst_dens = min(worst_dens, dens / bound)
        for _ in range(30):
            D = random.randint(1, 2); polys = [rand_poly(n, D) for _ in range(random.randint(1, 10))]
            pr = [sum(eval_poly(f, x) for x in Bs) / len(Bs) for f in polys]; L = max(sum(eval_poly(f, x) for f in polys) for x in C)
            if L == 0: continue
            lhs = sum(p ** beta for p in pr if p > 0); assert lhs <= L * z ** -D * (1 + 1e-12); worst_ratio = max(worst_ratio, lhs / (L * z ** -D)); cnt += 1
print(f"  n = 4, 25 random C, four (z, beta), every nonempty subset searched: the minimiser meets the density bound (smallest density/bound {worst_dens:.2f}); {cnt} random families: sum Pr_B[E_i]^beta <= L z^-D (largest ratio {worst_ratio:.4f})")

print("H4")
def h2(p): return -p * log2(p) - (1 - p) * log2(1 - p)
z = 1 / 256; beta = 0.5; lam = log2(1 + z); blow = beta / (beta - lam)
print(f"  lambda = {lam:.6f}; beta/(beta - lambda) = {blow:.5f}; ambient h = 1.25 r gives density 2^-{blow * 1.25:.4f}r in the cube, i.e. 2^-{blow * 1.25 - 1:.4f}r among blanks (claimed .27); extra loss = lambda h/(beta - lambda) = {lam / (beta - lam) * 1.25:.4f} r")
print(f"  record (H2(.02) + .02) r = {h2(.02) + .02:.4f} r (< .17); y draw success >= 1 - .01 - 2^-10 - .001 = {1 - .01 - 2 ** -10 - .001:.4f} (> .98); total .27 + .17 + log2(1/.98) + .25 = {.27 + .17 + log2(1 / .98) + .25:.4f} < 1")
print(f"  individual bits: h = Jr + o(Jr): density among blanks 2^-{blow - 1:.5f}Jr (claimed .012); drops <= (2e-5 + 1e-4) JN = 1.2e-4 JN < .001 JN; regions losing > .1N: < .01 J; record (H2(.002) + .002) Jr = {h2(.002) + .002:.4f} Jr (< .024); lift .98 - .012 - .024 = {.98 - .012 - .024:.3f} > .87")
for d, D in ((1, 1), (1, 2), (2, 3)):
    tau = (1e-4 / (2 * d * 256 ** D)) ** 2 * 0.99; k = ceil(100 * d / tau); C0 = 100 * k; T = 4 * d * C0
    print(f"  d = {d}, D = {D}: tau = {tau:.2e}, k = {k:.2e}, T = {T:.2e}; bias must be below .5/(T+1)^k = 2^-{k * log2(T + 1) + 1:.2e}; size bound 2^(r/(8k)) = 2^({1 / (8 * k):.1e} r)")
