#!/usr/bin/env python3
"""Project 222 (post 20351023): search for counterexamples to
      sum_z rank M(z) >= 2^(l - D) * rank M(0)
for matrix-valued multilinear polynomials M of degree <= D on l bits over GF(p).
WLOG M(0) = I_r (project and normalise).  Simulated annealing over the coefficient matrices c_S, 1 <= |S| <= D."""
import itertools, random, sys, time, math
random.seed(222)

def rank_mod(M, p):
    A = [row[:] for row in M]; n = len(A); m = len(A[0]); rk = 0
    for c in range(m):
        piv = next((i for i in range(rk, n) if A[i][c] % p), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]; inv = pow(A[rk][c], p - 2, p)
        for i in range(n):
            if i != rk and A[i][c] % p:
                f = A[i][c] * inv % p; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk
def values(coef, l, r, p):
    vals = {}
    for z in range(1 << l):
        acc = [[0] * r for _ in range(r)]
        for S, c in coef.items():
            if S & z == S:
                for i in range(r):
                    for j in range(r): acc[i][j] = (acc[i][j] + c[i][j]) % p
        vals[z] = acc
    return vals
def total_rank(coef, l, r, p): return sum(rank_mod(v, p) for v in values(coef, l, r, p).values())
def rand_lowrank(r, p, k):
    M = [[0] * r for _ in range(r)]
    for _ in range(k):
        u = [random.randrange(p) for _ in range(r)]; v = [random.randrange(p) for _ in range(r)]
        for i in range(r):
            for j in range(r): M[i][j] = (M[i][j] + u[i] * v[j]) % p
    return M
def search(l, D, r, p, seconds):
    masks = [S for S in range(1, 1 << l) if bin(S).count("1") <= D]; I = [[int(i == j) for j in range(r)] for i in range(r)]
    best = None; t0 = time.time(); target = r * 2 ** (l - D)
    while time.time() - t0 < seconds:
        coef = {0: [row[:] for row in I]}
        for S in masks: coef[S] = rand_lowrank(r, p, random.choice((0, 1, 1, 2, r)))
        cur = total_rank(coef, l, r, p); T = 2.0
        for it in range(1500):
            S = random.choice(masks); old = coef[S]
            if random.random() < 0.5: new = rand_lowrank(r, p, random.choice((0, 1, 2, r)))
            else:
                new = [row[:] for row in old]; i, j = random.randrange(r), random.randrange(r); new[i][j] = (new[i][j] + random.randrange(1, p)) % p
            coef[S] = new; val = total_rank(coef, l, r, p)
            if val <= cur or random.random() < math.exp((cur - val) / T): cur = val
            else: coef[S] = old
            T = max(0.05, T * 0.997)
            if best is None or cur < best[0]: best = (cur, {k: [row[:] for row in v] for k, v in coef.items()})
            if cur < target: return best, target
            if time.time() - t0 > seconds: break
    return best, target

budget = float(sys.argv[1]) if len(sys.argv) > 1 else 20
found = False
for (l, D) in ((3, 2), (4, 2), (4, 3), (5, 2), (5, 3), (5, 4), (6, 3)):
    for p in (2, 3, 5):
        for r in (2, 3):
            if l >= 6 and r == 3: continue
            (best, coef), target = search(l, D, r, p, budget)
            flag = "COUNTEREXAMPLE" if best < target else ("tight" if best == target else "")
            print(f"l = {l}, D = {D}, GF({p}), r = {r}: smallest sum of ranks found {best}; claimed lower bound r 2^(l-D) = {target}  {flag}", flush=True)
            if best < target:
                found = True; print("   coefficients:", {bin(k): v for k, v in coef.items() if any(any(row) for row in v)})
print("any counterexample:", found)
