#!/usr/bin/env python3
"""Project 171: exact small checks for post 20342718.

G1  a(P) + a(Q) = (2/M) sum over agreeing positions of (2P_j - 1) Delta_j <= 2 (1 - dist/M) delta
    (exact rationals, random instances), and the threshold margins: a(P) >= (1 - gamma/2) delta
    makes the test high, and then every Q at distance >= gamma M is low, at precision
    gamma delta / 4.
G2  Counting, exhaustively for M = 10, 12 and random labelings into 2^(rho M) labels: the masks
    with no same-label partner at distance >= gamma M number at most
    (labels) x (ball of radius gamma M); and for several independent blocks some P has both P
    and its complement certified on more than half of the blocks.
G3  The high-error count 3h/8 > h/4; rounds s = ceil(log(4r)/log(1/(1 - gamma/2))); atoms 2 M^s;
    the budget rho M against the polynomial-evaluation bound 4 (L + 1)."""
import math, random
from fractions import Fraction as Fr
random.seed(171)
print("G1")
for _ in range(3000):
    M = random.choice((8, 16, 32)); delta = Fr(1, random.choice((1, 4, 16)))
    D = [Fr(random.randint(-1000, 1000), 1000) * delta for _ in range(M)]
    P = [random.randrange(2) for _ in range(M)]; Q = [random.randrange(2) for _ in range(M)]
    a = lambda X: sum(((2 * X[j] - 1) * D[j] for j in range(M)), Fr(0)) / M
    agree = [j for j in range(M) if P[j] == Q[j]]; dist = M - len(agree)
    assert a(P) + a(Q) == Fr(2, M) * sum(((2 * P[j] - 1) * D[j] for j in agree), Fr(0))
    assert a(P) + a(Q) <= 2 * (1 - Fr(dist, M)) * delta
    assert a([1 - x for x in P]) == -a(P)
for g in (Fr(1, 4), Fr(1, 8), Fr(1, 16)):
    hi_est = (1 - g / 2) - g / 4; lo_est = 2 * (1 - g) - (1 - g / 2) + g / 4
    assert hi_est >= 1 - g and lo_est < 1 - g
    print(f"  gamma = {g}: a(P) >= (1 - gamma/2) delta gives estimates >= {hi_est} delta >= (1 - gamma) delta; partners have estimates <= {lo_est} delta < (1 - gamma) delta")
print("  3000 random instances: the identity and the bound hold exactly; a(complement) = -a(P)")
print("G2")
def ball(M, rad): return sum(math.comb(M, i) for i in range(0, rad))          # distance < rad
for (M, rho, gam) in ((10, 0.3, 0.2), (12, 0.25, 0.25), (12, 0.5, 0.1667)):
    nlab = 2 ** math.floor(rho * M); rad = math.ceil(gam * M); blocks = 9; full = (1 << M) - 1
    cert = []
    for bidx in range(blocks):
        lab = [random.randrange(nlab) for _ in range(1 << M)]; fib = {}
        for P in range(1 << M): fib.setdefault(lab[P], []).append(P)
        ok = [False] * (1 << M)
        for mem in fib.values():
            for P in mem:
                ok[P] = any(bin(P ^ Qm).count("1") >= rad for Qm in mem)
        unc = (1 << M) - sum(ok); assert unc <= nlab * ball(M, rad)
        cert.append(ok)
    good = sum(1 for P in range(1 << M) if sum(c[P] for c in cert) > blocks / 2 and sum(c[P ^ full] for c in cert) > blocks / 2)
    print(f"  M = {M}, {nlab} labels, distance >= {rad}: uncertified masks per block within the bound {nlab * ball(M, rad)} (of {1 << M}); "
          f"masks with both P and its complement certified on more than half of {blocks} blocks: {good}")
    assert good > 0
print("G3")
print(f"  certified blocks > h/(2g), each with >= 3g/4 high errors: more than 3h/8 > h/4")
for (n, d, gam, rho, K) in ((1000, 3, 0.125, 0.3, 64), (4000, 3, 0.0625, 0.6, 64)):
    r = n ** d; s = math.ceil(math.log(4 * r) / -math.log(1 - gam / 2)); H2 = -(gam * math.log2(gam) + (1 - gam) * math.log2(1 - gam))
    logM = n - math.log2(K)
    print(f"  n = {n}, gamma = {gam}, rho = {rho}: H2(gamma) = {H2:.3f} < 1 - rho = {1 - rho}: {H2 < 1 - rho}; rounds s = {s}; log2(atoms) = {1 + s * logM:.3e} "
          f"(cutoff n^2 = {n * n:.1e}; within: {1 + s * logM <= n * n}); budget g l <= rho L/K = {rho / K:.4f} L against the unconditional 4 (L + 1)")
