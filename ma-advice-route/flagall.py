#!/usr/bin/env python3
"""Project 232, item 7 (post 20352036): exact tests of the monomial flag bound (self-contained).

 F1  Weights: c_ab = f(a,b) - f(a+1,b) - f(a,b+1) + f(a+1,b+1) >= 0 on 0 <= a, b <= l (f = 0 outside), and the bracket
     f(p+1,q) + f(p,q+1) - f(p,q) >= 0 for 0 <= p, q <= l-1 (zero when p + q < H); all 0 <= H <= l <= 9, 0 <= j <= l.
 F2  The potential step: Phi(D) >= Phi(A) for random constant graded pairs (A, B) with grades <= l-1 (4 fields).
 F3  The flag bound itself: rank [z^S M(z)]_(all z, |S| <= j) >= rank M(0) * sum_{i <= j} C(H, i) for matrices of degree
     <= l - H; for j < H also with the row block z = 0 removed (the form of the conjecture in project 225).
     Random dense, sparse and low-rank-coefficient M, and conjugated diagonal products (the tight family).
 F4  The identification: the l-fold doubled matrix, restricted to columns of grade <= j, has the same rank as the flag
     matrix; and its entries with grade sum < H vanish."""
import itertools, random
from math import comb
random.seed(2327)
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
def fw(p_, q_, H, j, l):
    if p_ < 0 or q_ < 0 or p_ > l or q_ > l: return 0
    return sum(comb(max(H - p_ - q_, 0), i) for i in range(0, j - q_ + 1))
ok = True
for l in range(0, 10):
    for H in range(0, l + 1):
        for j in range(0, l + 1):
            for a in range(l + 1):
                for b in range(l + 1): ok &= fw(a, b, H, j, l) - fw(a + 1, b, H, j, l) - fw(a, b + 1, H, j, l) + fw(a + 1, b + 1, H, j, l) >= 0
            for p_ in range(l):
                for q_ in range(l):
                    br = fw(p_ + 1, q_, H, j, l) + fw(p_, q_ + 1, H, j, l) - fw(p_, q_, H, j, l); ok &= br >= 0 and (br == 0 or p_ + q_ >= H)
print("F1:", ok); assert ok
def prefix_rank(X, pg, qg, a, b, p):
    if a < 0 or b < 0: return 0
    rows = [i for i in range(len(pg)) if pg[i] <= a]; cols = [k for k in range(len(qg)) if qg[k] <= b]
    return rank_p([[X[i][k] for k in cols] for i in rows], p) if rows and cols else 0
def Phi(X, pg, qg, H, j, l, p):
    return sum((fw(a, b, H, j, l) - fw(a + 1, b, H, j, l) - fw(a, b + 1, H, j, l) + fw(a + 1, b + 1, H, j, l)) * prefix_rank(X, pg, qg, a, b, p) for a in range(l + 1) for b in range(l + 1))
def rand_mat(R, Cn, p, low):
    if not low: return [[random.randrange(p) for _ in range(Cn)] for _ in range(R)]
    k = random.randint(0, min(R, Cn)); U = [[random.randrange(p) for _ in range(k)] for _ in range(R)]; V = [[random.randrange(p) for _ in range(Cn)] for _ in range(k)]
    return [[sum(U[i][t] * V[t][c] for t in range(k)) % p for c in range(Cn)] for i in range(R)]
def make_D(A, B, p):
    R = len(A); Cn = len(A[0]); return [[(A[i][c] - B[i][c]) % p for c in range(Cn)] + [B[i][c] % p for c in range(Cn)] for i in range(R)] + [[(-B[i][c]) % p for c in range(Cn)] + [B[i][c] % p for c in range(Cn)] for i in range(R)]
FIELDS = (2, 3, 5, 10007); n2 = 0
for _ in range(2500):
    p = random.choice(FIELDS); l = random.randint(1, 5); H = random.randint(0, l); j = random.randint(0, l); R, Cn = random.randint(1, 4), random.randint(1, 4)
    pg = [random.randint(0, l - 1) for _ in range(R)]; qg = [random.randint(0, l - 1) for _ in range(Cn)]; A = rand_mat(R, Cn, p, random.random() < 0.6); B = rand_mat(R, Cn, p, random.random() < 0.6)
    if random.random() < 0.2: B = [r[:] for r in A]
    D = make_D(A, B, p); assert Phi(D, pg + [g + 1 for g in pg], qg + [g + 1 for g in qg], H, j, l, p) >= Phi(A, pg, qg, H, j, l, p); n2 += 1
print(f"F2: Phi(D) >= Phi(A) in {n2} random graded pairs (rectangular, 4 fields)")
def rand_poly(l, R, Cn, deg, p, kind):
    coef = {}
    for S in range(1 << l):
        if bin(S).count("1") > deg: continue
        if kind == "dense": m = rand_mat(R, Cn, p, False)
        elif kind == "sparse": m = [[random.randrange(p) if random.random() < 0.3 else 0 for _ in range(Cn)] for _ in range(R)]
        else:
            u = [random.randrange(p) for _ in range(R)]; v = [random.randrange(p) for _ in range(Cn)]; m = [[u[i] * v[c] % p for c in range(Cn)] for i in range(R)]
        coef[S] = m
    return coef
def tight_poly(l, r, deg, p):
    Ks = [random.sample(range(l), deg) for _ in range(r)]
    while True:
        Pm = rand_mat(r, r, p, False); Qm = rand_mat(r, r, p, False)
        if rank_p(Pm, p) == r and rank_p(Qm, p) == r: break
    coef = {}
    for S in range(1 << l):
        dg = [((-1) ** bin(S).count("1")) % p if all((S >> i) & 1 == 0 or i in Ks[k] for i in range(l)) else 0 for k in range(r)]
        coef[S] = [[sum(Pm[i][k] * dg[k] * Qm[k][c] for k in range(r)) % p for c in range(r)] for i in range(r)]
    return coef
def evalM(coef, z, R, Cn, p):
    out = [[0] * Cn for _ in range(R)]
    for S, m in coef.items():
        if S & z == S:
            for i in range(R):
                for c in range(Cn): out[i][c] = (out[i][c] + m[i][c]) % p
    return out
def flag_rank(vals, l, R, Cn, j, p, with_origin=True):
    Ss = [S for S in range(1 << l) if bin(S).count("1") <= j]; rows = []
    for z in range(0 if with_origin else 1, 1 << l):
        for i in range(R): rows.append([vals[z][i][c] if S & z == S else 0 for S in Ss for c in range(Cn)])
    return rank_p(rows, p)
n3 = 0; eq3 = 0; n3b = 0; tight3 = 0
for trial in range(700):
    p = random.choice(FIELDS); l = random.randint(1, 4); H = random.randint(0, l); kind = random.choice(("dense", "sparse", "rank1", "tight", "tight"))
    if kind == "tight": R = Cn = random.randint(1, 2); coef = tight_poly(l, R, l - H, p)
    else: R, Cn = random.randint(1, 3), random.randint(1, 3); coef = rand_poly(l, R, Cn, l - H, p, kind)
    vals = [evalM(coef, z, R, Cn, p) for z in range(1 << l)]; r0 = rank_p(vals[0], p)
    for j in range(0, l + 1):
        target = r0 * sum(comb(H, i) for i in range(j + 1)); fr = flag_rank(vals, l, R, Cn, j, p); assert fr >= target; n3 += 1; eq3 += fr == target; tight3 += kind == "tight" and fr == target
        if j < H: assert flag_rank(vals, l, R, Cn, j, p, with_origin=False) == fr; n3b += 1
print(f"F3: flag bound holds in {n3} (M, j) cases, l <= 4, 4 fields (equality in {eq3}, of which {tight3} in the tight family); for j < H removing the row block z = 0 does not change the rank ({n3b} cases)")
n4 = 0
for trial in range(120):
    p = random.choice(FIELDS); l = random.randint(1, 3); H = random.randint(0, l); R, Cn = random.randint(1, 2), random.randint(1, 3); coef = rand_poly(l, R, Cn, l - H, p, random.choice(("dense", "sparse")))
    # iterate the doubling on functions of the remaining variables: mats[y] for y in the cube of the first k variables
    mats = {z: evalM(coef, z, R, Cn, p) for z in range(1 << l)}; pg = [0] * R; qg = [0] * Cn
    for k in range(l - 1, -1, -1):
        mats = {y: make_D(mats[y], mats[y | (1 << k)], p) for y in range(1 << k)}; pg = pg + [g + 1 for g in pg]; qg = qg + [g + 1 for g in qg]
    Dl = mats[0]; assert all(Dl[i][c] == 0 for i in range(len(pg)) for c in range(len(qg)) if pg[i] + qg[c] < H)
    vals = [evalM(coef, z, R, Cn, p) for z in range(1 << l)]
    for j in range(l + 1): assert prefix_rank(Dl, pg, qg, l, j, p) == flag_rank(vals, l, R, Cn, j, p); n4 += 1
print(f"F4: doubled matrix: entries of grade sum < H vanish, and its rank on columns of grade <= j equals the flag rank, in {n4} (M, j) cases")
