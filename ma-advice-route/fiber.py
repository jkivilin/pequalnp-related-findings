#!/usr/bin/env python3
"""Project 234 (posts 20352135, 20352148): exact small tests (self-contained).

 A1  Downsets: sum of |S| over a downset of size m is <= m log2(m) / 2: all downsets on 5 coordinates (7581).
 A2  The fiber inequality sum_{K_y > 0} t^|y| K_y^(log2(1+t)) <= N Q^H and the section mean K_0 2^(-2 E[|z| | y=0]) <= 2^(-H) N
     for random polynomials (scalar over GF(2), GF(3); 2x2 matrices over GF(2)) on m + l <= 7 bits with every split.
 A3  The coin-classifier arithmetic: 1170^11700 < 2^11599 521^5210 649^6490 (exact integers); the exponent as a function
     of the degree; the largest admissible degree at weight 0.521 n.
 B1  L(W) (total degree of a degree-ordered basis of polynomial functions on W over GF(2)), delta(W) >= 0, delta = 0 on
     affine flats, the split inequality L(W) <= L(A) + L(B) + min(a, b) and m delta(W) >= a delta(A) + b delta(B) for
     every affine bit; random W in GF(2)^n, n <= 8.
 B2  eta against delta: the largest eta / delta over random sets, near-flats and a hill-climbing search (n <= 7),
     against the proved constant 64 / (log2 3 - 4/3) = 254.4.
 B3  The hashing step exactly: over ALL linear maps GF(2)^n -> GF(2)^k (n = 4, 5; 2m <= 2^k < 4m), the average mass on
     fibres that are bad triples, against eta m^2 2^(-2k) / 4 and eta / 64.
 B4  Isolation: d(u) subadditive; E_{v,w} d(v+w) = eta; for eta < 1/16: K = {d <= 1/2} is a subspace, d <= 4 eta on K,
     |K| <= m / (1 - 4 eta), |W triangle (v + K)| <= (4 + 4/(1 - 4 eta)) eta m  (<= 12 eta m); near-flats in GF(2)^8."""
import itertools, random
from fractions import Fraction as Fr
from math import log2, comb
random.seed(234)
# ---------- A1
def downsets(n):
    if n == 0: return [frozenset(), frozenset([0])]
    prev = downsets(n - 1); out = []
    for D0 in prev:
        for D1 in prev:
            if D1 <= D0: out.append(D0 | frozenset(s | (1 << (n - 1)) for s in D1))
    return out
ds = downsets(5); ok = all(sum(bin(s).count("1") for s in D) <= len(D) * log2(len(D)) / 2 + 1e-9 for D in ds if D); eq = sum(1 for D in ds if D and abs(sum(bin(s).count("1") for s in D) - len(D) * log2(len(D)) / 2) < 1e-9)
print(f"A1: {len(ds)} downsets on 5 coordinates: total degree <= m log2(m)/2 in all: {ok}; equality in {eq} (the subcubes)"); assert ok
# ---------- A2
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
nA2 = 0; tightA2 = 0; worstA2 = 0.0
for trial in range(500):
    p, r = random.choice(((2, 1), (3, 1), (2, 2))); tot = random.randint(2, 7); H = random.randint(0, tot); dens = random.choice((1.0, 0.5, 0.25))
    kind = random.choice(("random", "random", "product"))
    if kind == "product" and r == 1:
        Kset = random.sample(range(tot), tot - H); coef = {S: [[((-1) ** bin(S).count("1")) % p]] for S in range(1 << tot) if all((S >> i) & 1 == 0 or i in Kset for i in range(tot))}
    else: coef = {S: [[random.randrange(p) if random.random() < dens else 0 for _ in range(r)] for _ in range(r)] for S in range(1 << tot) if bin(S).count("1") <= tot - H}
    ranks = []
    for x in range(1 << tot):
        M = [[0] * r for _ in range(r)]
        for S, cm in coef.items():
            if S & x == S:
                for i in range(r):
                    for j in range(r): M[i][j] = (M[i][j] + cm[i][j]) % p
        ranks.append(rank_p(M, p))
    N = sum(ranks)
    if N == 0: continue
    for my in range(0, tot + 1):          # y = low my bits, z = the rest
        Ky = {}; wz = {}
        for x in range(1 << tot):
            y = x & ((1 << my) - 1); Ky[y] = Ky.get(y, 0) + ranks[x]; wz[y] = wz.get(y, 0) + ranks[x] * bin(x >> my).count("1")
        for t in (0.0, 0.2, 0.5, 0.8, 1.0):
            Q = (1 + t) / 2; lhs = sum((t ** bin(y).count("1") if (t > 0 or y) else 1.0) * K ** log2(1 + t) for y, K in Ky.items() if K > 0) if t > 0 else (1.0 if Ky.get(0, 0) > 0 else 0.0)
            rhs = N * Q ** H; assert lhs <= rhs * (1 + 1e-9); nA2 += 1; tightA2 += abs(lhs - rhs) < 1e-9 * rhs; worstA2 = max(worstA2, lhs / rhs)
        if Ky.get(0, 0) > 0: assert Ky[0] * 2 ** (-2 * wz[0] / Ky[0]) <= 2 ** (-H) * N * (1 + 1e-9)
print(f"A2: fiber inequality and section mean hold in {nA2} (polynomial, split, t) cases (m + l <= 7; scalar GF(2), GF(3); 2x2 over GF(2)); equality in {tightA2}")
# ---------- A3
lhs = 1170 ** 11700; rhs = 2 ** 11599 * 521 ** 5210 * 649 ** 6490; print(f"A3: 1170^11700 < 2^11599 521^5210 649^6490: {lhs < rhs}; log2(rhs/lhs) = {log2(rhs) - log2(lhs):.3f} (per 10000 units of n)"); assert lhs < rhs
def expo(d, w=0.521, Rr=3.01):
    Hh = Rr - d; t = w / (Hh - w); Q = (1 + t) / 2; return (Rr - 1) - w * log2(t) + Hh * log2(Q)
layer = 3.01 * (-(0.521 / 3.01) * log2(0.521 / 3.01) - (1 - 0.521 / 3.01) * log2(1 - 0.521 / 3.01)); lo, hi = 1.0, 2.4
for _ in range(60):
    mid = (lo + hi) / 2
    if expo(mid) < 1.9999: lo = mid
    else: hi = mid
print(f"A3: error exponent at degree 1.84 n (t = 521/649): {expo(1.84):.6f} n; at 1.71 n: {expo(1.71):.6f} n; layer size exponent {layer:.7f} n; the exponent stays below 1.9999 up to degree {lo:.4f} n, and below the layer exponent minus 0.001 up to {max(d / 10000 for d in range(10000, 24000) if expo(d / 10000) < layer - 0.001):.4f} n")
# ---------- B: sets of points as lists of ints
def L_of(W, n):
    """Total degree of a degree-ordered basis of the polynomial functions on W over GF(2)."""
    W = list(W); m = len(W); basis = []; L = 0; rk = 0
    for dg in range(n + 1):
        for S in (s for s in range(1 << n) if bin(s).count("1") == dg):
            v = 0
            for idx, x in enumerate(W):
                if x & S == S: v |= 1 << idx
            for b in basis: v = min(v, v ^ b)
            if v: basis.append(v); basis.sort(reverse=True); L += dg; rk += 1
            if rk == m: return L
    return L
def delta(W, n): m = len(W); return log2(m) - 2 * L_of(W, n) / m
def eta_of(W):
    Ws = set(W); m = len(W); bad = 0
    for x in W:
        for y in W:
            xy = x ^ y
            for z in W: bad += (xy ^ z) not in Ws
    return Fr(bad, m ** 3)
def parity(x): return bin(x).count("1") & 1
nB1 = 0; minslack = 9.9
for trial in range(400):
    n = random.randint(2, 8); m = random.randint(1, min(1 << n, 40)); W = random.sample(range(1 << n), m); LW = L_of(W, n); dW = log2(m) - 2 * LW / m; assert dW >= -1e-9
    for _ in range(4):
        lam = random.randrange(1, 1 << n); A = [x for x in W if parity(x & lam) == 0]; B = [x for x in W if parity(x & lam) == 1]
        if len(A) < len(B): A, B = B, A
        if not B: continue
        LA, LB = L_of(A, n), L_of(B, n); assert LW <= LA + LB + len(B); a, b = len(A), len(B)
        sl = m * dW - (a * (log2(a) - 2 * LA / a) + b * (log2(b) - 2 * LB / b)); assert sl >= -1e-9; minslack = min(minslack, sl); nB1 += 1
flat_ok = True
for n in range(1, 8):
    for dim in range(0, n + 1):
        gens = []
        while len(gens) < dim:
            g = random.randrange(1, 1 << n); span = {0}
            for h in gens: span |= {s ^ h for s in span}
            if g not in span: gens.append(g)
        span = {0}
        for h in gens: span |= {s ^ h for s in span}
        off = random.randrange(1 << n); flat_ok &= abs(delta([s ^ off for s in span], n)) < 1e-12
print(f"B1: delta >= 0 on 400 random sets (n <= 8); split inequality and m delta(W) >= a delta(A) + b delta(B) in {nB1} random affine splits (smallest slack {minslack:.4f}); delta = 0 on random affine flats of every dimension: {flat_ok}"); assert flat_ok
CONST = 64 / (log2(3) - 4 / 3); best = 0.0; nB2 = 0; best_set = None
def ratio(W, n):
    d = delta(W, n); e = float(eta_of(W)); return (e / d if d > 1e-12 else (0.0 if e == 0 else float("inf"))), e, d
for trial in range(600):
    n = random.randint(2, 7); kind = random.choice(("random", "nearflat", "nearflat", "union"))
    if kind == "random": W = random.sample(range(1 << n), random.randint(3, min(1 << n, 28)))
    else:
        dim = random.randint(1, min(n, 5)); span = {0}
        while len(span) < 1 << dim:
            g = random.randrange(1, 1 << n)
            if g not in span: span |= {s ^ g for s in span}
        W = set(span)
        if kind == "nearflat":
            for _ in range(random.randint(1, 3)):
                x = random.randrange(1 << n); W ^= {x}
        else: W |= {s ^ random.randrange(1, 1 << n) for s in random.sample(sorted(span), max(1, len(span) // 2))}
        W = sorted(W)
        if len(W) < 3: continue
    r_, e, d = ratio(W, n); assert e <= CONST * d + 1e-9; nB2 += 1
    if r_ > best and r_ < float("inf"): best = r_; best_set = (n, sorted(W))
for run in range(25):
    n = random.randint(4, 6); W = set(random.sample(range(1 << n), random.randint(4, 14))); cur, _, _ = ratio(sorted(W), n)
    for step in range(150):
        x = random.randrange(1 << n); W2 = W ^ {x}
        if len(W2) < 3: continue
        r2, e2, d2 = ratio(sorted(W2), n); assert e2 <= CONST * d2 + 1e-9
        if r2 >= cur and r2 < float("inf"): W, cur = W2, r2
    nB2 += 1
    if cur > best: best = cur; best_set = (n, sorted(W))
print(f"B2: eta <= {CONST:.1f} delta in {nB2} sets and search runs; largest eta / delta found = {best:.3f} (at n = {best_set[0]}, |W| = {len(best_set[1])}); the 3-point set has eta/delta = {float(eta_of([0, 1, 2])) / (log2(3) - 4 / 3):.3f}")
# ---------- B3
def hash_mass(W, n, k):
    m = len(W); Ws = set(W); total = Fr(0); cols_iter = itertools.product(range(1 << k), repeat=n); cnt = 0
    for cols in cols_iter:
        fib = {}
        for x in W:
            h = 0
            for i in range(n):
                if (x >> i) & 1: h ^= cols[i]
            fib.setdefault(h, []).append(x)
        mass = 0
        for pts in fib.values():
            if len(pts) == 3 and (pts[0] ^ pts[1] ^ pts[2]) not in Ws: mass += 3
        total += Fr(mass, m); cnt += 1
    return total / cnt
okB3 = True; rows = []
for (n, k, m) in ((4, 3, 3), (4, 3, 4), (4, 3, 4), (5, 3, 4), (4, 4, 5), (4, 4, 7)):
    W = random.sample(range(1 << n), m); e = eta_of(W); avg = hash_mass(W, n, k); lb = e * m * m * Fr(1, 4 ** k) / 4; okB3 &= avg >= lb and lb >= e / 64 or (e == 0); rows.append(f"(n={n},k={k},m={m}: eta={float(e):.3f}, mass={float(avg):.4f}, bound={float(lb):.4f})")
print("B3: average mass on bad-triple fibres over all linear maps >= eta m^2 2^(-2k)/4 >= eta/64:", okB3, "; ".join(rows)); assert okB3
# ---------- B4
n = 8; nB4 = 0; nsub = 0; worst_ratio = 0.0
for trial in range(60):
    dim = random.randint(4, 7); span = {0}
    while len(span) < 1 << dim:
        g = random.randrange(1, 1 << n)
        if g not in span: span |= {s ^ g for s in span}
    off = random.randrange(1 << n); W = {s ^ off for s in span}
    for _ in range(random.randint(0, max(1, len(W) // 40))): W ^= {random.randrange(1 << n)}
    W = sorted(W); Ws = set(W); m = len(W); d = [Fr(m - sum(1 for x in W if (x ^ u) in Ws), m) for u in range(1 << n)]; e = eta_of(W)
    assert sum(d[v ^ w] for v in W for w in W) == e * m * m                      # E d(v+w) = eta
    for _ in range(300):
        u1, u2 = random.randrange(1 << n), random.randrange(1 << n); assert d[u1 ^ u2] <= d[u1] + d[u2]
    nB4 += 1
    if e < Fr(1, 16):
        K = [u for u in range(1 << n) if d[u] <= Fr(1, 2)]; Ks = set(K); assert all(d[u] <= 4 * e for u in K); assert all((u1 ^ u2) in Ks for u1 in K for u2 in K); assert len(K) * (1 - 4 * e) <= m
        v = min(W, key=lambda v: sum(d[v ^ w] for w in W)); assert sum(d[v ^ w] for w in W) <= e * m; flat = {v ^ u for u in K}; sd = len(flat ^ Ws)
        assert sd <= (4 + 4 / (1 - 4 * e)) * e * m and sd <= 12 * e * m; nsub += 1
        if e > 0: worst_ratio = max(worst_ratio, sd / float(e * m))
print(f"B4: subadditivity and E d(v+w) = eta in {nB4} near-flats in GF(2)^8; with eta < 1/16 ({nsub} cases): K is a subspace, d <= 4 eta on K, |K| <= m/(1-4 eta), symmetric difference <= (4 + 4/(1-4 eta)) eta m; largest observed symmetric difference / (eta m) = {worst_ratio:.3f}")
