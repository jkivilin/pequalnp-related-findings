#!/usr/bin/env python3
"""Project 233 (post 20352090): exact tests and the endpoint numbers (self-contained).

 V1  g(k) = E phi(Bin(k, 1/2)): g(k) - 2 g(k+1) + g(k+2) = (1/4) E[phi(X) - 2 phi(X+1) + phi(X+2)], X ~ Bin(k), and
     2 g(k+1) - g(k) = E phi(1 + X); exact fractions, random phi, k <= 12.
 V2  The step: Psi_phi(D) >= Psi_phi(A) + Psi_{phi(1 + .)}(B) with Psi_phi(X) = sum g(p+q) Delta_pq, on random constant graded
     rectangular pairs (4 fields), phi decreasing convex nonnegative.
 V3  sum_z phi(|z|) rank M(z) <= E phi(Bin(H, 1/2)) sum_z rank M(z) for degree <= l - H, l <= 5: phi = (s+1-w)_+, t^w,
     1/(1+w), random decreasing convex sequences, and decreasing convex sequences with negative values.
     Also: the inequality FAILS for some non-convex decreasing phi (the indicator [w <= s]) -- count of failures.
 V4  sum_{i<=s} (s+1-i) C(H,i) <= C(H,s) (1-rho)^(-2), rho = s/(H-s+1), for all 2s <= H <= 60 (exact).
 V5  The endpoint R = n^4, H = n^2 - 2n, |W| <= 2^(n^2), s = n/log2 n, n = 2^(2^m), m = 3..6: the bound
     (1 - 2/n)^s (1 - rho)^(-2) on the covered fraction of the weight-s layer (50-digit decimals); for m = 3, 4 also the
     sharper exact value 2^(2n) sum_{i<=s} (s+1-i) C(H,i) / C(R,s).  For comparison the same formula at n = 64, 1024
     (s = floor(n/log2 n), where n/log2 n is not an integer)."""
import random
from fractions import Fraction as Fr
from math import comb, log2
from decimal import Decimal as Dc, getcontext
random.seed(233); getcontext().prec = 60
def gfun(phi, k): return sum(Fr(comb(k, i), 2 ** k) * phi(i) for i in range(k + 1))
def rand_convex(top, neg=False):
    """Random nonincreasing convex sequence on 0..top (decrements nonincreasing), nonnegative unless neg."""
    dec = sorted((Fr(random.randint(0, 9), random.randint(1, 4)) for _ in range(top)), reverse=True); vals = [sum(dec)]
    for d in dec: vals.append(vals[-1] - d)
    if neg:
        shift = Fr(random.randint(1, 20)); vals = [v - shift for v in vals]
    return lambda w, vals=vals: vals[w] if w < len(vals) else vals[-1]
ok = True
for _ in range(200):
    phi = rand_convex(16, random.random() < 0.5)
    for k in range(13):
        ok &= gfun(phi, k) - 2 * gfun(phi, k + 1) + gfun(phi, k + 2) == sum(Fr(comb(k, i), 2 ** k) * (phi(i) - 2 * phi(i + 1) + phi(i + 2)) for i in range(k + 1)) / 4
        ok &= 2 * gfun(phi, k + 1) - gfun(phi, k) == sum(Fr(comb(k, i), 2 ** k) * phi(i + 1) for i in range(k + 1))
print("V1:", ok); assert ok
def rank_p(rows, p):
    A = [r[:] for r in rows]; rk = 0; nc = len(A[0]) if A else 0
    for c in range(nc):
        piv = next((i for i in range(rk, len(A)) if A[i][c] % p), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]; inv = pow(A[rk][c], p - 2, p); A[rk] = [(x * inv) % p for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] % p:
                f = A[i][c]; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        rk += 1
        if rk == len(A): break
    return rk
def prefix_rank(X, pg, qg, a, b, p):
    if a < 0 or b < 0: return 0
    rows = [i for i in range(len(pg)) if pg[i] <= a]; cols = [k for k in range(len(qg)) if qg[k] <= b]
    return rank_p([[X[i][k] for k in cols] for i in rows], p) if rows and cols else 0
def Psi(X, pg, qg, phi, p):
    r = lambda a, b: prefix_rank(X, pg, qg, a, b, p)
    return sum(gfun(phi, a + b) * (r(a, b) - r(a - 1, b) - r(a, b - 1) + r(a - 1, b - 1)) for a in range(max(pg) + 1) for b in range(max(qg) + 1))
def rand_mat(R, Cn, p, low):
    if not low: return [[random.randrange(p) for _ in range(Cn)] for _ in range(R)]
    k = random.randint(0, min(R, Cn)); U = [[random.randrange(p) for _ in range(k)] for _ in range(R)]; V = [[random.randrange(p) for _ in range(Cn)] for _ in range(k)]
    return [[sum(U[i][t] * V[t][c] for t in range(k)) % p for c in range(Cn)] for i in range(R)]
FIELDS = (2, 3, 5, 10007); n2 = 0
for _ in range(2000):
    p = random.choice(FIELDS); R, Cn = random.randint(1, 4), random.randint(1, 4); pg = [random.randint(0, 3) for _ in range(R)]; qg = [random.randint(0, 3) for _ in range(Cn)]
    A = rand_mat(R, Cn, p, random.random() < 0.6); B = [r[:] for r in A] if random.random() < 0.2 else rand_mat(R, Cn, p, random.random() < 0.6); phi = rand_convex(12); phi1 = lambda w, phi=phi: phi(w + 1)
    D = [[(A[i][c] - B[i][c]) % p for c in range(Cn)] + [B[i][c] for c in range(Cn)] for i in range(R)] + [[(-B[i][c]) % p for c in range(Cn)] + [B[i][c] for c in range(Cn)] for i in range(R)]
    assert Psi(D, pg + [g + 1 for g in pg], qg + [g + 1 for g in qg], phi, p) >= Psi(A, pg, qg, phi, p) + Psi(B, pg, qg, phi1, p); n2 += 1
print(f"V2: Psi_phi(D) >= Psi_phi(A) + Psi_shifted(B) in {n2} random graded rectangular pairs")
def evalM(coef, z, R, Cn, p):
    out = [[0] * Cn for _ in range(R)]
    for S, m in coef.items():
        if S & z == S:
            for i in range(R):
                for c in range(Cn): out[i][c] = (out[i][c] + m[i][c]) % p
    return out
n3 = 0; eq3 = 0; bad_ind = 0; n_ind = 0
for _ in range(1200):
    p = random.choice(FIELDS); l = random.randint(1, 5); H = random.randint(0, l); kind = random.choice(("dense", "sparse", "rank1", "product"))
    if kind == "product":
        R = Cn = 1; K = random.sample(range(l), l - H); coef = {S: [[((-1) ** bin(S).count("1")) % p]] for S in range(1 << l) if all((S >> i) & 1 == 0 or i in K for i in range(l))}
    else:
        R, Cn = random.randint(1, 3), random.randint(1, 3); coef = {}
        for S in range(1 << l):
            if bin(S).count("1") <= l - H:
                if kind == "dense": coef[S] = rand_mat(R, Cn, p, False)
                elif kind == "sparse": coef[S] = [[random.randrange(p) if random.random() < 0.3 else 0 for _ in range(Cn)] for _ in range(R)]
                else:
                    u = [random.randrange(p) for _ in range(R)]; v = [random.randrange(p) for _ in range(Cn)]; coef[S] = [[u[i] * v[c] % p for c in range(Cn)] for i in range(R)]
    ranks = [rank_p(evalM(coef, z, R, Cn, p), p) for z in range(1 << l)]; tot = sum(ranks); s_ = random.randint(0, l)
    phis = [lambda w, s_=s_: Fr(max(s_ + 1 - w, 0)), lambda w: Fr(1, 3) ** w, lambda w: Fr(1, 1 + w), rand_convex(l), rand_convex(l, True)]
    for phi in phis:
        lhs = sum(phi(bin(z).count("1")) * ranks[z] for z in range(1 << l)); rhs = gfun(phi, H) * tot; assert lhs <= rhs; n3 += 1; eq3 += lhs == rhs
    ind = lambda w, s_=s_: Fr(int(w <= s_)); n_ind += 1; bad_ind += sum(ind(bin(z).count("1")) * ranks[z] for z in range(1 << l)) > gfun(ind, H) * tot
print(f"V3: the convex inequality holds in {n3} (M, phi) cases, l <= 5 (equality in {eq3}); for the non-convex indicator [w <= s] it fails in {bad_ind} of {n_ind} cases")
ok = all(sum((s + 1 - i) * comb(H, i) for i in range(s + 1)) * (1 - Fr(s, H - s + 1)) ** 2 <= comb(H, s) for H in range(0, 61) for s in range(0, H // 2 + 1))
print("V4:", ok); assert ok
print("V5:")
def bound(n, s):
    H = n * n - 2 * n; R = n ** 4; rho = Dc(s) / Dc(H - s + 1)
    # log2 of 2^(n^2 - H) (H/R)^s (1 - rho)^(-2)
    lg = Dc(2 * n) + Dc(s) * (Dc(H) / Dc(R)).ln() / Dc(2).ln() - 2 * (1 - rho).ln() / Dc(2).ln(); return lg, rho
for m in (3, 4, 5, 6):
    n = 2 ** (2 ** m); s = n // (2 ** m); assert s * (2 ** m) == n; lg, rho = bound(n, s); val = (Dc(2).ln() * lg).exp()
    line = f"  m = {m}: n = 2^{2 ** m}, s = {s if s < 10 ** 6 else '2^' + str(int(log2(s)))}: (1 - 2/n)^s (1 - rho)^(-2) = {val:.12f} (1 - 2/log2 n = {1 - 2 / 2 ** m:.6f}); rho n = {float(rho * n):.4f}"
    if m <= 4:
        H = n * n - 2 * n; R = n ** 4; c = 1; acc = 0; terms = []
        for i in range(s + 1):
            terms.append(c); c = c * (H - i) // (i + 1)
        num = sum((s + 1 - i) * terms[i] for i in range(s + 1)); crs = 1
        for i in range(s): crs = crs * (R - i) // (i + 1)
        exact = Fr(num * 2 ** (2 * n), crs); line += f"; exact 2^(2n) sum (s+1-i) C(H,i) / C(R,s) = {float(exact):.12f}"
    print(line); assert val < 1
for n in (64, 1024, 4096):
    s = int(n // log2(n)); lg, rho = bound(n, s); print(f"  for comparison n = {n}, s = floor(n/log2 n) = {s} (n/log2 n = {n / log2(n):.3f}): log2 of the same bound = {float(lg):+.2f}  (no obstruction when positive)")
