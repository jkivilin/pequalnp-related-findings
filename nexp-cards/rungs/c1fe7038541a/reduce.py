#!/usr/bin/env python3
"""Card c1fe7038541a (self-contained; python3 -I reduce.py).
Reduction lemma.  f = XOR of s indicators of affine subspaces A_1..A_s of F_2^r, density delta.  Fix t.  Let g be the
XOR over the A_j of codimension <= t, and for each A_j of larger codimension let B_j be a subspace of codimension
exactly t containing A_j.  For ANY list D of points let eps be the largest of |Pr_D[h = 1] - Pr_U[h = 1]| over the
at most s + 1 functions h in {g} + {indicator of B_j}; all of them are F_2-polynomials of degree <= t.  Claim:
      Pr_D[f = 1]  >=  delta - 2 s 2^-t - (s + 1) eps.
Check: random instances with r <= 10, random and adversarially small lists D; the inequality must hold every time.
Then the parameter table for the card: s = n^c, t = ceil(c log2 n) + 4, eps = 1 / (6 (n^c + 1))."""
import random, math
rng = random.Random(3)
def rand_subspace(r, codim):
    # affine subspace as list of (mask, bit) constraints, linearly independent masks
    cons = []; basis = []
    while len(cons) < codim:
        m = rng.randrange(1, 1 << r)
        # independence test by elimination
        v = m
        for b in basis: v = min(v, v ^ b)
        if v == 0: continue
        basis.append(v); basis.sort(reverse=True)
        cons.append((m, rng.randint(0, 1)))
    return cons
def member(cons, x): return all((bin(m & x).count("1") & 1) == b for m, b in cons)
viol = 0; trials = 0; slack_min = 1e9
for _ in range(600):
    r = rng.randint(4, 10); s = rng.randint(1, 8); t = rng.randint(1, 4)
    subs = [rand_subspace(r, rng.randint(0, min(r, 7))) for _ in range(s)]
    low = [A for A in subs if len(A) <= t]; high = [A for A in subs if len(A) > t]
    Bs = [A[:t] for A in high]
    pts = range(1 << r)
    f = [sum(member(A, x) for A in subs) & 1 for x in pts]
    g = [sum(member(A, x) for A in low) & 1 for x in pts]
    Bi = [[int(member(B, x)) for x in pts] for B in Bs]
    delta = sum(f) / (1 << r)
    for kind in range(3):
        if kind == 0: D = [rng.randrange(1 << r) for _ in range(rng.randint(1, 40))]
        elif kind == 1: D = [x for x in pts if f[x] == 0][:rng.randint(1, 30)] or [0]   # tries to miss f
        else: D = [x for x in pts if g[x] == 1 and f[x] == 0][:20] or [rng.randrange(1 << r)]
        prD = lambda h: sum(h[x] for x in D) / len(D)
        prU = lambda h: sum(h) / (1 << r)
        eps = max([abs(prD(h) - prU(h)) for h in [g] + Bi])
        lhs = prD(f); rhs = delta - 2 * s * 2.0 ** -t - (s + 1) * eps
        trials += 1
        if lhs < rhs - 1e-12: viol += 1
        slack_min = min(slack_min, lhs - rhs)
print(f"reduction inequality: {trials} trials, violations {viol}, smallest slack {slack_min:.4f}")
print("parameters for the card (delta = 2/3; need 2 s 2^-t <= 1/6 and (s+1) eps <= 1/6):")
for n, c in ((64, 1), (64, 2), (1024, 1), (1024, 2), (1024, 3)):
    s = n ** c; t = math.ceil(c * math.log2(n)) + 4; eps = 1 / (6 * (s + 1))
    lost = 2 * s * 2.0 ** -t + (s + 1) * eps
    # sum of t small-bias generators: needs bias eps0 with 16 * eps0^(1/2^(t-1)) <= eps (from memory), seed about 2 t log2(1/eps0)
    log_inv_eps0 = 2 ** (t - 1) * math.log2(16 / eps)
    print(f"  n={n} c={c}: s={s}, degree t={t}, eps={eps:.2e}, total loss {lost:.3f} <= 1/3; "
          f"small-bias-sum seed ~ {2 * t * log_inv_eps0:.3g} bits versus budget O(n) = {n}")
