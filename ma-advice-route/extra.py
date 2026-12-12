#!/usr/bin/env python3
"""Project 216 (post 20350155): exact check of the certificate table, the drift, and simulations of the prefix rule.

X1  Drift: for random tag systems (y-sites with 0, 1 or 2 distinct tags of 64, each tag on <= U sites) and random k-sets P:
    sum over tags outside P of X = (64 - k) - (s_O + 2 f)/U, D = k - (s_P + c + e)/U, and
    sum X >= k - 2 D  whenever the number of sites is <= 32 U.  Counts how often "crossing weight >= k - 2D" itself fails.
    A system with more than 32 U sites (all single-tag, every tag full) violates the drift and the lemma.
X2  The certificate table, every inequality in exact rationals.
X3  The prefix conditioning: for a random system and a fixed eight-set I, Pr[I in P] under the uniform-permutation rule
    (simulated) against Pr[I in 14-prefix] * E_process[(3/7)[D_13 >= a] + (4/7)[D_14 >= 1 + a]] (simulated) and the bound.
X4  The numbers of the application."""
import random, itertools
from fractions import Fraction as Fr
from math import comb, log2
random.seed(216)
a = Fr(1, 32)

def rand_system(U, nsites, style):
    deg = [0] * 64; sites = []
    for _ in range(nsites):
        if style == "pairs":
            j = random.randrange(32); t = (2 * j, 2 * j + 1)
        else:
            kind = random.random(); nt = 2 if kind < 0.8 else (1 if kind < 0.95 else 0)
            t = tuple(random.sample(range(64), nt))
        if all(deg[x] < U for x in t):
            for x in t: deg[x] += 1
            sites.append(t)
    return sites, deg
def D_of(P, sites, U):
    Pset = set(P); touched = sum(1 for t in sites if any(x in Pset for x in t)); return Fr(len(Pset)) - Fr(touched, U)

print("X1")
cnt = 0; crossfail = 0
for trial in range(400):
    U = random.choice((8, 20, 50)); nsites = random.randint(U, 32 * U); sites, deg = rand_system(U, nsites, random.choice(("mixed", "mixed", "pairs")))
    assert len(sites) <= 32 * U
    k = random.randint(8, 14); P = set(random.sample(range(64), k)); D = D_of(P, sites, U)
    tot = sum(D_of(P | {t}, sites, U) - D for t in range(64) if t not in P)
    sP = sum(1 for t in sites if len(t) == 1 and t[0] in P); sO = sum(1 for t in sites if len(t) == 1 and t[0] not in P)
    e = sum(1 for t in sites if len(t) == 2 and t[0] in P and t[1] in P); f = sum(1 for t in sites if len(t) == 2 and t[0] not in P and t[1] not in P); c = sum(1 for t in sites if len(t) == 2) - e - f
    assert tot == (64 - k) - Fr(sO + 2 * f, U) and D == k - Fr(sP + c + e, U) and tot >= k - 2 * D
    assert all(0 <= D_of(P | {t}, sites, U) - D <= 1 for t in range(64) if t not in P)
    crossfail += Fr(c, U) < k - 2 * D; cnt += 1
print(f"  {cnt} random systems with at most 32U sites: 0 <= X <= 1; sum of X over outside tags = (64-k) - (s_O + 2f)/U >= k - 2D in all; the literal claim 'crossing weight >= k - 2D' fails in {crossfail} of them (single-tag sites)")
U = 10; sites = [(t,) for t in range(64) for _ in range(U)]; P = set(range(13)); D = D_of(P, sites, U)
print(f"  counter-system with 64U single-tag sites (every tag full): D(P) = {D} for |P| = 13, every X = 0 < (k - 2D)/(64 - k); the rule always takes the 12-prefix: Pr[I in P] = C(12,8)/C(64,8) = {comb(12, 8)}/C(64,8), below .363 C(14,8)/C(64,8) = {0.363 * comb(14, 8):.0f}/C(64,8). So the lemma needs 'at most 32U sites' (true in the application)")

print("X2")
T = {13: (0, 571, 786, 0), 12: (107, 470, 595, 544), 11: (196, 406, 427, 511), 10: (266, 363, 281, 464), 9: (321, 332, 155, 422), 8: (363, 309, 49, 387)}
T = {k: tuple(Fr(v, 1000) for v in row) for k, row in T.items()}
base = Fr(428, 1000); ok = True
A, B, C, S = T[13]; ex13 = (13 - 2 * (1 + a)) / 51
r1 = (base <= Fr(3, 7), B <= Fr(4, 7), C >= 1 - ex13, A == 0); ok &= all(r1)
print(f"  k = 13: .428 <= 3/7: {r1[0]}; B <= 4/7: {r1[1]}; C = {float(C):.3f} >= 1 - (13 - 2(1+a))/51 = {float(1 - ex13):.5f}: {r1[2]}")
for k in (12, 11, 10, 9, 8):
    A, B, C, S = T[k]; A2, B2, C2, _ = T[k + 1]
    c1 = A <= A2 + S * ((k - 2 * a) / (64 - k) - a); c2 = B <= B2; c3 = B * (2 - C2) <= Fr(4, 7); c4 = C >= C2 - (k - 2 * (1 + a)) / (64 - k)
    c5 = all(A2 + S * y <= base + B2 * max(Fr(0), y - C2) for y in (Fr(0), C2, Fr(1))); c6 = S >= 0 and base + B * (2 - C2) <= 1
    ok &= c1 and c2 and c3 and c4 and c5 and c6
    print(f"  k = {k}: A <= A' + S((k-2a)/(64-k) - a): {c1} (slack {float(A2 + S * ((k - 2 * a) / (64 - k) - a) - A):.5f}); B <= B': {c2}; B(2 - C') <= 4/7: {c3} (slack {float(Fr(4, 7) - B * (2 - C2)):.5f}); "
          f"C >= C' - (k-2(1+a))/(64-k): {c4} (slack {float(C - C2 + (k - 2 * (1 + a)) / (64 - k)):.5f}); A' + S y <= .428 + B' max(0, y - C') at y = 0, C', 1: {c5}; .428 + B(2 - C') <= 1: {c6}")
assert ok
val = Fr(363, 1000) * comb(14, 8) / comb(64, 8)
print(f"  all inequalities hold exactly.  .363 C(14,8)/C(64,8) = {float(val):.6e} > 2^-22 = {2.0 ** -22:.6e}: {val > Fr(1, 2 ** 22)} (ratio {float(val * 2 ** 22):.4f})")

print("X3")
def process_reward(I, sites, U, trials):
    acc = 0.0; others = [t for t in range(64) if t not in I]
    for _ in range(trials):
        add = random.sample(others, 6); D13 = D_of(set(I) | set(add[:5]), sites, U); D14 = D_of(set(I) | set(add), sites, U)
        acc += 3 / 7 * (D13 >= a) + 4 / 7 * (D14 >= 1 + a)
    return acc / trials
def rule_prob(I, sites, U, trials):
    hit = 0; inpre = 0; Iset = set(I)
    for _ in range(trials):
        # condition on I in the 14-prefix by building the permutation prefix directly
        pre = random.sample(sorted(Iset) + random.sample([t for t in range(64) if t not in Iset], 6), 14)
        if D_of(pre, sites, U) >= 1 + a: P = pre
        elif D_of(pre[:13], sites, U) >= a: P = pre[:13]
        else: P = pre[:12]
        hit += Iset <= set(P)
    return hit / trials
for style, U, ns in (("mixed", 20, 640), ("pairs", 20, 640), ("mixed", 20, 300), ("pairs", 10, 320)):
    sites, deg = rand_system(U, ns, style); I = random.sample(range(64), 8) if style == "mixed" else [2 * j for j in random.sample(range(32), 8)]
    pr = process_reward(I, sites, U, 4000); rp = rule_prob(I, sites, U, 4000)
    print(f"  {style}, U = {U}, {len(sites)} sites: E_process[reward] ~ {pr:.3f} (>= .363); Pr[I in P | I in 14-prefix] ~ {rp:.3f} (>= the process value up to sampling noise)")
    assert pr >= 0.34 and rp >= pr - 0.04

print("X4")
step = Fr(609, 1024) - Fr(1, 2 ** 20) - Fr(1, 2 ** 22)
print(f"  untouched y: 1 - (13 - 1/32)/32 = {float(1 - (13 - a) / 32):.6f} = 609/1024; per draw {float(step):.6f} > .5947; .5947^4 = {0.5947 ** 4:.5f} > 1/8; log2(1/.5947) = {log2(1 / 0.5947):.5f}; total exponent {log2(1 / 0.5947) + 0.25:.5f} < 1 (margin {1 - log2(1 / 0.5947) - 0.25:.5f} r)")
