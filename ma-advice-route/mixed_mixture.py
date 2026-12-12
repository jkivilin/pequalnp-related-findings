#!/usr/bin/env python3
"""Checks for project 136 (the uniform-mixture argument of post 20336936).  Exact rational
arithmetic in M1-M3; M4 uses floating complex numbers (tolerance 1e-9).

M1.  The frozen/fresh split.  For R monochromatic M-tuples, fixed sum S (with S + M*R odd, as
     the block length is odd), odd m and j = nearest integer to (R - m - S/M)/2:
     |S + M(2j - R + m)| < M, 0 <= j <= R - m, and the block majority equals Maj_m of the m
     fresh bits for every setting of them.
M2.  The likelihood ratio of the constructed law against uniform at weight y is
     2^(R-m) C(m, y-j) / C(R, y); checked against a direct enumeration for small R.  The
     successive ratio is >= 1 iff j(R+1) >= (R-m)(y+1).
M3.  The domination constant max_y of that ratio, for M = 3 and M = 5 with the post's
     parameters (R = c_M L, m about R/4, |S| = 4 sqrt(L)), as L grows.
M4.  One block, exhaustively: L = 5, all polynomials P of degree <= 2 over F_2 and all linear
     phases mod 3: max |E (-1)^(Maj_5 + P(x)) w^(a.x)|; and L = 3 (where Maj_3 has degree 2)."""
import itertools, math
from fractions import Fraction as Fr
from math import comb

def jrule(R, m, S, M):
    t = Fr(R - m) / 2 - Fr(S, 2 * M)
    j = math.floor(t + Fr(1, 2))
    return j
print("M1")
cnt = 0
for M in (3, 5):
    for R in range(4, 41):
        for m in range(1, R // 2 + 1, 2):
            for S in range(-12, 13):
                if (S + M * R) % 2 == 0: continue
                j = jrule(R, m, S, M)
                if not (0 <= j <= R - m): continue
                off = S + M * (2 * j - R + m)
                assert abs(off) < M, (R, m, S, M, j, off)
                for y in range(m + 1):
                    tot = off + M * (2 * y - m)
                    assert tot != 0 and (tot > 0) == (2 * y > m)
                cnt += 1
print(f"  {cnt} parameter sets (M = 3, 5; R <= 40): offset below M in absolute value, majority = Maj_m of the fresh bits")

print("M2")
for R, m, j in ((6, 3, 1), (7, 3, 2), (8, 3, 3), (8, 5, 1)):
    law = {}
    for pos in itertools.combinations(range(R), m):
        rest = [i for i in range(R) if i not in pos]
        fr = list(itertools.combinations(rest, j))
        for ones in fr:
            for bits in range(1 << m):
                x = sum(1 << i for i in ones) | sum(1 << pos[t] for t in range(m) if (bits >> t) & 1)
                law[x] = law.get(x, 0) + Fr(1, comb(R, m) * len(fr) * (1 << m))
    assert sum(law.values()) == 1
    for x in range(1 << R):
        y = bin(x).count("1")
        lr = Fr(2 ** (R - m) * (comb(m, y - j) if 0 <= y - j <= m else 0), comb(R, y))
        assert law.get(x, 0) * 2 ** R == lr
    for y in range(j, j + m):
        a = Fr(2 ** (R - m) * comb(m, y - j), comb(R, y)); b = Fr(2 ** (R - m) * comb(m, y + 1 - j), comb(R, y + 1))
        assert (b >= a) == (j * (R + 1) >= (R - m) * (y + 1))
    print(f"  R = {R}, m = {m}, j = {j}: the law's density against uniform is 2^(R-m) C(m, y-j)/C(R, y) at every point; "
          f"successive-ratio rule holds")

print("M3")
for M in (3, 5):
    cM = Fr(2, 2 ** M) / M * Fr(9, 10)              # a 0.9 fraction of the expected number of monochromatic tuples
    for L in (201, 801, 3201, 12801, 51201, 204801):
        R = int(cM * L); m = R // 4; m -= (m % 2 == 0)
        worst = 0
        for S in (-int(4 * L ** 0.5), 0, int(4 * L ** 0.5)):
            if (S + M * R) % 2 == 0: S += 1
            j = jrule(R, m, S, M)
            if not (0 <= j <= R - m): worst = None; break
            ys = range(j, j + m + 1)
            # log of the ratio to avoid huge integers
            best = max(math.lgamma(m + 1) - math.lgamma(y - j + 1) - math.lgamma(m - y + j + 1)
                       - (math.lgamma(R + 1) - math.lgamma(y + 1) - math.lgamma(R - y + 1)) + (R - m) * math.log(2) for y in ys)
            worst = max(worst, math.exp(best))
        if worst is None:
            print(f"  M = {M}, L = {L}: R = {R}, m = {m}: outside the regime (4 sqrt(L)/M exceeds R - m; j out of range)")
        else:
            print(f"  M = {M}, L = {L}: R = {R}, m = {m}: largest likelihood ratio over y and |S| <= 4 sqrt(L): {worst:.3f}")

print("M4")
import cmath
w3 = cmath.exp(2j * cmath.pi / 3)
for L in (3, 5):
    pts = list(itertools.product((0, 1), repeat=L))
    maj = [1 if sum(x) * 2 > L else 0 for x in pts]
    mons = [c for d in range(3) for c in itertools.combinations(range(L), d)]
    monv = [[1 if all(x[i] for i in c) else 0 for x in pts] for c in mons]
    # all quadratic phases as sign vectors, built incrementally (Gray-free: 2^len(mons) vectors)
    signs = [[1] * len(pts)]
    for mv in monv:
        signs = signs + [[s * (-1 if b else 1) for s, b in zip(sv, mv)] for sv in signs]
    best = 0
    for a in itertools.product(range(3), repeat=L):
        base = [(-1) ** maj[i] * w3 ** (sum(ai * xi for ai, xi in zip(a, pts[i])) % 3) for i in range(len(pts))]
        for sv in signs:
            v = abs(sum(b * s for b, s in zip(base, sv))) / len(pts)
            if v > best: best = v
    print(f"  L = {L}: max over {len(signs)} polynomials of degree <= 2 and {3 ** L} linear phases mod 3: {best:.6f}")

print("M5  (the constant as a function of the window |S| <= tau*sqrt(L); L = 204801)")
for M in (3, 5):
    cM = Fr(2, 2 ** M) / M * Fr(9, 10); L = 204801
    R = int(cM * L); m = R // 4; m -= (m % 2 == 0)
    for tau in (0.5, 1, 2, 4):
        worst = 0
        for S in (-int(tau * L ** 0.5), int(tau * L ** 0.5)):
            if (S + M * R) % 2 == 0: S += 1
            j = jrule(R, m, S, M)
            best = max(math.lgamma(m + 1) - math.lgamma(y - j + 1) - math.lgamma(m - y + j + 1)
                       - (math.lgamma(R + 1) - math.lgamma(y + 1) - math.lgamma(R - y + 1)) + (R - m) * math.log(2)
                       for y in range(j, j + m + 1))
            worst = max(worst, math.exp(best))
        print(f"  M = {M}, tau = {tau}: largest likelihood ratio {worst:.4g}")
