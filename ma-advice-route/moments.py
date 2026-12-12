#!/usr/bin/env python3
"""Project 211 A (post 20349582): exact and numeric checks of the continuous moment bound and its projection version.

M1  Downsets: sum_{T in D} z^|T| <= |D|^(log2(1+z)) for random downsets and real z >= 1; the scalar step
    A^a + z B^a <= (A+B)^a for A >= B, a = log2(1+z) >= 1.
M2  On small W of height h (XORs of h-flats; supports of random polynomials): the greedy masks form a downset; the Gram
    matrix of the evaluation matrix is invertible and has a perfect matching inside {|S u T| >= h};
    M(p) <= sum_{S in D} p^|S| <= p^h sum_T p^-|T| <= p^h |W|^(log2(1+1/p)).
M3  The claim log2 M(pq) <= c + q^alpha (k log2(1+p) + c log2(1/p) - c) on a grid of (p, q); monotonicity of (log2 M(p) - c) p^-alpha.
M4  The projection bound sum_y K_y^lambda (pq)^|y| <= 2^(A c + lambda h) for random affine surjections.
M5  The numbers of the two applications."""
import itertools, random
from math import log, log2
random.seed(2112)
ALPHA = 1 / (2 * log(2))

def rank(vs):
    basis = {}; r_ = 0
    for v in vs:
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; r_ += 1; break
    return r_
def height_of(pts, R):
    h = 0
    while h <= R:
        for S in itertools.combinations(range(R), h):
            m = sum(1 << c for c in S)
            if sum(1 for p in pts if p & m == m) & 1: return h
        h += 1
    return h
def flat(R, h):
    while True:
        vecs = [random.randrange(1, 1 << R) for _ in range(h)]
        if rank(vecs) == h: break
    base = random.randrange(1 << R); out = set()
    for bits in range(1 << h):
        x = base
        for i in range(h):
            if (bits >> i) & 1: x ^= vecs[i]
        out.add(x)
    return out
def rand_W(R):
    kind = random.random()
    if kind < 0.6:
        h = random.randint(1, R - 1); S = set()
        for _ in range(random.randint(1, 4)): S ^= flat(R, h)
        return sorted(S)
    deg = random.randint(1, R - 1); tab = [0] * (1 << R)
    for m in range(1 << R):
        if bin(m).count("1") <= deg and random.random() < 0.5: tab[m] = 1
    for i in range(R):
        for x in range(1 << R):
            if (x >> i) & 1: tab[x] ^= tab[x ^ (1 << i)]
    return [x for x in range(1 << R) if tab[x]]

print("M1")
cnt = 0
for trial in range(2000):
    n = random.randint(1, 7); gens = [random.randrange(1 << n) for _ in range(random.randint(1, 6))]; D = set()
    for g in gens:
        sub = g
        while True:
            D.add(sub)
            if sub == 0: break
            sub = (sub - 1) & g
    for z in (1.0, 1.3, 2.0, 3.7, 16.0, 1000.0):
        assert sum(z ** bin(t).count("1") for t in D) <= len(D) ** log2(1 + z) * (1 + 1e-9); cnt += 1
for z in (1.0, 1.01, 1.5, 2.0, 5.0, 100.0):
    a = log2(1 + z)
    for A in range(1, 50):
        for B in range(1, A + 1): assert A ** a + z * B ** a <= (A + B) ** a * (1 + 1e-12)
print(f"  {cnt} (downset, z) cases with real z >= 1: weight <= |D|^log2(1+z); A^a + z B^a <= (A+B)^a for all 1 <= B <= A < 50 (equality at A = B)")

print("M2-M4")
def matching(adj, n):
    match = [-1] * n
    def tryk(u, seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            if match[v] == -1 or tryk(match[v], seen): match[v] = u; return True
        return False
    return sum(tryk(u, set()) for u in range(n))
cases = 0; proj = 0; worst3 = 0.0; worst4 = 0.0; worst2 = 0.0
grid = [0.02, 0.1, 0.3, 0.5, 0.8, 1.0]
for trial in range(220):
    R = random.choice((5, 6, 7, 8)); W = rand_W(R)
    if not W or len(W) > 150: continue
    N = len(W); h = height_of(W, R); k = log2(N); c = k - h; assert c >= -1e-9
    # greedy masks, degree then lex
    idx = {p: i for i, p in enumerate(W)}; masks = sorted(range(1 << R), key=lambda s: (bin(s).count("1"), s)); basis = {}; D = []; rows = []
    for s in masks:
        v0 = sum(1 << idx[p] for p in W if p & s == s); v = v0
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; D.append(s); rows.append(v0); break
        if len(D) == N: break
    assert len(D) == N; Dset = set(D)
    assert all((s & ~(1 << i)) in Dset for s in D for i in range(R) if (s >> i) & 1)                 # downset
    gram = [[bin(rows[i] & rows[j]).count("1") & 1 for j in range(N)] for i in range(N)]
    assert rank([sum(b << j for j, b in enumerate(r_)) for r_ in gram]) == N
    assert all(not gram[i][j] or bin(D[i] | D[j]).count("1") >= h for i in range(N) for j in range(N))
    adj = [[j for j in range(N) if gram[i][j]] for i in range(N)]; assert matching(adj, N) == N
    wts = [bin(p).count("1") for p in W]; dw = [bin(s).count("1") for s in D]
    def M(p): return sum(p ** w for w in wts)
    prev = None
    for p in [0.01, 0.03, 0.1, 0.2, 0.35, 0.5, 0.7, 0.85, 1.0]:
        m1 = M(p); m2 = sum(p ** w for w in dw); m3 = p ** h * sum(p ** -w for w in dw); m4 = p ** h * N ** log2(1 + 1 / p)
        assert m1 <= m2 * (1 + 1e-9) and m2 <= m3 * (1 + 1e-9) and m3 <= m4 * (1 + 1e-9); worst2 = max(worst2, m1 / m4)
        phi = (log2(m1) - c) * p ** -ALPHA; assert prev is None or phi >= prev - 1e-9; prev = phi
    for p in grid:
        for q in grid:
            lhs = log2(M(p * q)); rhs = c + q ** ALPHA * (k * log2(1 + p) + c * log2(1 / p) - c); assert lhs <= rhs + 1e-9; worst3 = max(worst3, lhs - rhs)
    cases += 1
    # M4: random affine surjections
    for _ in range(3):
        m = random.randint(0, R)
        while True:
            Mx = [random.randrange(1 << R) for _ in range(R)]
            if rank(list(Mx)) == R: break
        sh = random.randrange(1 << R); K = {}
        for x in W:
            y = sum((bin(x & Mx[i]).count("1") & 1) << i for i in range(R)) ^ sh; y &= (1 << m) - 1; K[y] = K.get(y, 0) + 1
        for p in grid:
            for q in grid:
                lam = q ** ALPHA * log2(1 + p); A = 1 + q ** ALPHA * (log2(1 + 1 / p) - 1)
                lhs = sum(Kv ** lam * (p * q) ** bin(y).count("1") for y, Kv in K.items()); rhs = 2 ** (A * c + lam * h)
                assert lhs <= rhs * (1 + 1e-9); worst4 = max(worst4, lhs / rhs)
        proj += 1
print(f"  {cases} supports (R = 5..8, heights computed directly): the greedy masks are a downset; the Gram matrix is invertible, supported on |S u T| >= h, and has a perfect matching; the chain M(p) <= ... <= p^h |W|^log2(1+1/p) holds (largest M/bound {worst2:.4f}); (log2 M - c) p^-alpha is nondecreasing")
print(f"  the claim holds on the 6 x 6 grid of (p, q) for all of them (largest lhs - rhs = {worst3:.2e}); the projection bound on {proj} random affine surjections (largest lhs/rhs = {worst4:.4f})")

print("M5")
for lg in (20, 40, 80, 160):
    n = 2.0 ** lg; a = 4; g = 2; t = n / lg
    for C in (1.75, 1.99):
        k = n ** g; c = C * n; p = n ** (1 - g); q = lg ** -2.0
        br = k * log2(1 + p) + c * log2(1 / p) - c; lm = c + q ** ALPHA * br; ball = t * log2(2.718281828 * n ** a / t); lhs = lm + t * log2(1 / (p * q))
        print(f"  n = 2^{lg}, C = {C}: q^alpha * bracket = {q ** ALPHA * br / n:.3f} n; log2 |W cap B_t| <= {lhs / n:.3f} n; log2 C(R, t) = {ball / n:.3f} n; excluded: {lhs < ball}")
for lg in (40, 160, 250):
    n = 2.0 ** lg; C = 2.5; beta = 1.4; t = n / lg; p = n ** (1 - beta); q = lg ** -2.0; lam = q ** ALPHA * log2(1 + p); A = 1 + q ** ALPHA * (log2(1 + 1 / p) - 1)
    cnt_ = A * C * n + lam * n ** beta + t * log2(1 / (p * q)); ball = t * log2(2.718281828 * n ** 4 / t)
    print(f"  projection, n = 2^{lg}, C = 2.5, beta = 1.4: A = {A:.3f}; log2(count of low-degree ball fibres) <= {cnt_ / n:.3f} n (limit C + beta - 1 = {C + beta - 1}); ball {ball / n:.3f} n")
