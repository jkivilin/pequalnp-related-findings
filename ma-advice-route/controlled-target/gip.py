#!/usr/bin/env python3
"""Checks for project 137 (GIP against (-1)^P w^Q).  Phases are kept as exponents mod 6
(exact) and only the final sums are evaluated in floating point (tolerance 1e-9).

G1.  The delta law.  For D shifts h_1..h_D and x on one bit, the alternating sum
     sum_S (-1)^(D-|S|) (x xor h_S) is 0 unless all shifts are 1, and then +-2^(D-1) with the
     sign given by x.  Exhaustive, D = 1..5.
G2.  E_delta 2^(-wt(B^T delta)) <= (1 - 2^(-D-1))^rank(B) for random matrices B over F_3
     (exact enumeration of delta, in rational arithmetic).
G3.  The large-cut inequality end to end: for random P (degree <= D over F_2) and random
     ternary quadratic Q, and every cut of whole blocks, C^(2^D) <= E_delta 2^(-wt(B^T delta))
     with B the cross matrix of the cut.  D = 1 (k = 3, 4) and D = 2 (k = 2).
G4.  The block norm: for EVERY function q from F_2^(D+1) to F_3, the U^(D+1) norm to the power
     2^(D+1) of (-1)^AND * w^q is at most 7/8.  D = 1 (81 functions), D = 2 (6,561 functions).
G5.  The completion identity: symmetric matrices over F_3 with small maximal cut rank over
     whole blocks; for the maximising cut and an invertible minor (I, J), every entry between
     two distinct blocks not meeting I or J equals A[i,J] A[I,J]^-1 A[I,j].
G6.  Observed correlations: the largest C over random (P, Q) for D = 1, k = 2..5."""
import itertools, random, cmath
from fractions import Fraction as Fr
W6 = [cmath.exp(2j * cmath.pi * e / 6) for e in range(6)]

print("G1")
for D in range(1, 6):
    for x in (0, 1):
        for hs in itertools.product((0, 1), repeat=D):
            d = 0
            for S in itertools.product((0, 1), repeat=D):
                bit = x ^ (sum(s & h for s, h in zip(S, hs)) & 1)
                d += (-1) ** (D - sum(S)) * bit
            if all(hs): assert d == (1 - 2 * x) * (-1) ** (D - 1) * 2 ** (D - 1) and d % 3 != 0
            else: assert d == 0
print("  alternating sums: 0 unless every shift flips the bit, else +-2^(D-1) (nonzero mod 3), D = 1..5")

def rank3(M):
    M = [r[:] for r in M]; rk = 0
    if not M or not M[0]: return 0
    for c in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][c] % 3), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; inv = M[rk][c] % 3
        M[rk] = [(v * inv) % 3 for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % 3: f = M[i][c]; M[i] = [(v - f * u) % 3 for v, u in zip(M[i], M[rk])]
        rk += 1
    return rk
def edelta(B, D):
    """exact E 2^(-wt(B^T delta)), delta_i in {0 (1-2^-D), +c, -c (2^-D-1 each)}, c = 2^(D-1) mod 3"""
    nx = len(B); ny = len(B[0]) if B else 0
    c = pow(2, D - 1, 3); tot = Fr(0)
    for dl in itertools.product((0, 1, 2), repeat=nx):
        pr = Fr(1)
        for v in dl: pr *= (1 - Fr(1, 2 ** D)) if v == 0 else Fr(1, 2 ** (D + 1))
        vec = [sum(B[i][j] * (0 if dl[i] == 0 else (c if dl[i] == 1 else -c)) for i in range(nx)) % 3 for j in range(ny)]
        tot += pr * Fr(1, 2 ** sum(1 for v in vec if v))
    return tot
print("G2")
random.seed(1); cnt = 0
for trial in range(400):
    nx = random.randint(1, 6); ny = random.randint(1, 6); D = random.randint(1, 3)
    B = [[random.randrange(3) if random.random() < 0.6 else 0 for _ in range(ny)] for _ in range(nx)]
    r = rank3(B)
    assert edelta(B, D) <= (1 - Fr(1, 2 ** (D + 1))) ** r; cnt += 1
print(f"  {cnt} random matrices: E 2^(-wt) <= (1 - 2^(-D-1))^rank")

def corr_setup(k, D):
    n = k * (D + 1)
    pts = list(itertools.product((0, 1), repeat=n))
    H = [sum(all(x[b * (D + 1) + t] for t in range(D + 1)) for b in range(k)) & 1 for x in pts]
    mons = [c for d in range(D + 1) for c in itertools.combinations(range(n), d)]
    return n, pts, H, mons
def rand_instance(n, pts, mons):
    P = [m for m in mons if random.random() < 0.5]
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n): A[i][j] = A[j][i] = random.randrange(3)
    lin = [random.randrange(3) for _ in range(n)]
    return P, A, lin
def corr(n, pts, H, P, A, lin):
    tot = 0
    for idx, x in enumerate(pts):
        p = sum(all(x[i] for i in m) for m in P) & 1
        q = (sum(A[i][j] for i in range(n) for j in range(i + 1, n) if x[i] and x[j]) + sum(l for l, xi in zip(lin, x) if xi)) % 3
        tot += W6[(3 * ((H[idx] + p) & 1) + 2 * q) % 6]
    return abs(tot) / len(pts)
print("G3")
random.seed(2)
for k, D, trials in ((3, 1, 40), (4, 1, 12), (2, 2, 40)):
    n, pts, H, mons = corr_setup(k, D); worst = 0.0; cuts = 0
    for trial in range(trials):
        P, A, lin = rand_instance(n, pts, mons)
        if trial % 4 == 0:                                   # low-rank cross structure
            u = [random.randrange(3) for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n): A[i][j] = A[j][i] = (u[i] * u[j]) % 3
        C = corr(n, pts, H, P, A, lin)
        for mask in range(1, 1 << (k - 1)):
            X = [b * (D + 1) + t for b in range(k) if (mask >> b) & 1 for t in range(D + 1)]
            Y = [i for i in range(n) if i not in X]
            if len(X) > 6: continue
            B = [[A[i][j] for j in Y] for i in X]
            bound = float(edelta(B, D))
            assert C ** (2 ** D) <= bound + 1e-9, (C, bound)
            worst = max(worst, C ** (2 ** D) / bound); cuts += 1
    print(f"  k = {k}, D = {D}: {trials} random (P, Q), {cuts} cuts: C^(2^D) <= E 2^(-wt(B^T delta)) always (largest ratio {worst:.3f})")

print("G4")
for D in (1, 2):
    m = D + 1; N = 1 << m
    andv = [1 if z == N - 1 else 0 for z in range(N)]
    combos = []
    for z in range(N):
        for hs in itertools.product(range(N), repeat=m):
            terms = []
            for S in range(1 << m):
                pt = z
                for s in range(m):
                    if (S >> s) & 1: pt ^= hs[s]
                terms.append((pt, 1 if (m - bin(S).count("1")) % 2 == 0 else -1))
            sgn = sum(andv[pt] for pt, _ in terms) & 1
            combos.append((sgn, terms))
    best = 0.0
    for q in itertools.product(range(3), repeat=N):
        cnt6 = [0] * 6
        for sgn, terms in combos:
            e = sum(sg * q[pt] for pt, sg in terms) % 3
            cnt6[(3 * sgn + 2 * e) % 6] += 1
        val = sum(c * W6[e] for e, c in enumerate(cnt6)) / len(combos)
        assert abs(val.imag) < 1e-9 and val.real > -1e-9
        best = max(best, val.real)
    print(f"  D = {D}: all {3 ** N} local ternary functions: largest U^{m} norm^(2^{m}) of (-1)^AND w^q = {best:.6f} (claim <= 7/8 = 0.875)")
    assert best <= 0.875 + 1e-9

print("G5")
random.seed(3); done = 0; ranks = {}
while done < 200:
    k = random.randint(4, 6); bs = random.randint(2, 3); n = k * bs; rr = random.randint(1, 2)
    U = [[random.randrange(3) for _ in range(rr)] for _ in range(n)]
    K = [[random.randrange(3) for _ in range(rr)] for _ in range(rr)]
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i // bs != j // bs:
                A[i][j] = sum(U[i][a] * (K[a][b] + K[b][a]) * U[j][b] for a in range(rr) for b in range(rr)) % 3
            elif i != j: A[i][j] = A[j][i] if j > i and False else random.randrange(3)
    for i in range(n):
        for j in range(i): A[i][j] = A[j][i]
    best = (-1, None)
    for mask in range(1, 1 << (k - 1)):
        X = [i for i in range(n) if (mask >> (i // bs)) & 1]; Y = [i for i in range(n) if i not in X]
        r = rank3([[A[i][j] for j in Y] for i in X])
        if r > best[0]: best = (r, (X, Y))
    r, (X, Y) = best
    if r == 0: continue
    # an invertible r x r minor
    found = None
    for I in itertools.combinations(X, r):
        for J in itertools.combinations(Y, r):
            if rank3([[A[i][j] for j in J] for i in I]) == r: found = (I, J); break
        if found: break
    I, J = found
    frozen = {i // bs for i in I} | {j // bs for j in J}
    rest = [i for i in range(n) if i // bs not in frozen]
    ok = True
    for i in rest:
        for j in rest:
            if i // bs == j // bs: continue
            Mx = [[A[a][b] for b in J] + [A[a][j]] for a in I] + [[A[i][b] for b in J] + [A[i][j]]]
            assert rank3(Mx) == r            # i.e. the entry equals the rank-r completion
    ranks[r] = ranks.get(r, 0) + 1; done += 1
print(f"  {done} symmetric matrices with small cut rank (maximal ranks seen {dict(sorted(ranks.items()))}): every entry between distinct "
      f"remaining blocks equals the completion (bordered minor has rank r)")

print("G6")
random.seed(4)
for k in (2, 3, 4, 5):
    n, pts, H, mons = corr_setup(k, 1); best = 0.0
    for trial in range(60 if k < 5 else 12):
        P, A, lin = rand_instance(n, pts, mons)
        if trial % 3 == 0:
            for i in range(n):
                for j in range(n):
                    if i // 2 != j // 2: A[i][j] = 0
        best = max(best, corr(n, pts, H, P, A, lin))
    print(f"  D = 1, k = {k}: largest correlation seen over random (P, Q): {best:.4f}   ((3/4)^(k/2) = {0.75 ** (k / 2):.4f})")
