#!/usr/bin/env python3
"""Project 213 (post 20349749): the recursion built exactly at small sizes, and its cost in exact integer arithmetic.

E1  The flag identity: sum_{i=2..j} alpha_i C(j, i) = 1 mod 2 for 2 <= j <= 400, alpha_i = (i-1) mod 2.
E2  Flags in one group, exhaustive: for groups of up to 9 coordinates and chunk sizes 1..3, every x of weight <= r:
    G_i(x) = 0 when weight < i, and sum_i G_i(x) = [weight >= 2].
E3  The whole recursion as an explicit list of terms ("ones inside S" times a product of elementary symmetric
    polynomials on chunks), for several small (N, B, r): the XOR of all terms is 1 at every weight <= r; every term has
    |S| <= r B and degree <= r; the charge sum 2^d.
E4  Padding, on R = 22 bits (h = 4, t = 2): each term becomes (indicator of a subspace of dimension h + d) x polynomial;
    the XOR has degree <= R - h (exact ANF), equals 1 on the ball, and has support <= 2^h * (charge).
E5  The cost recursion in exact integers for real parameters (R = n^4, h = n^2 - 2n, t = floor(n/log2 n), B = floor(h/t),
    least primes q_s >= R/(sB)): log2(2^h * Cost(F_t)) against n^2."""
import itertools, sys
from math import comb, log2, ceil, floor
import numpy as np
sys.setrecursionlimit(10000)

def is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def next_odd_prime(x):
    x = max(3, x)
    while not is_prime(x) or x == 2: x += 1
    return x
alpha = lambda i: (i - 1) & 1

print("E1:", all(sum(alpha(i) * comb(j, i) for i in range(2, j + 1)) % 2 == 1 for j in range(2, 401)), "(sum of even binomials is 2^(j-1), minus 1)")

# ---- terms: (S as frozenset of coordinates, tuple of (chunk frozenset, i)) ; value = [ones in S] * prod C(|x & chunk|, i) mod 2
def flag_terms(group, Bsz, i):
    chunks = [frozenset(group[k:k + Bsz]) for k in range(0, len(group), Bsz)]; out = []
    for P in itertools.combinations(chunks, i):
        for sz in range(i + 1):
            for Pp in itertools.combinations(P, sz):
                out.append((frozenset().union(*Pp) if Pp else frozenset(), ()))
    if alpha(i):
        for c in chunks: out.append((c, ((c, i),)))
    return out
def eval_terms(terms, ones):
    v = 0
    for S, fac in terms:
        if ones <= S:
            ok = 1
            for c, i in fac:
                if comb(len(ones & c), i) % 2 == 0: ok = 0; break
            v ^= ok
    return v

cnt = 0
for size in range(1, 10):
    for Bsz in (1, 2, 3):
        group = list(range(size)); r = min(size, 5); flags = {i: flag_terms(group, Bsz, i) for i in range(2, r + 1)}
        for w in range(0, r + 1):
            for ones in itertools.combinations(group, w):
                o = frozenset(ones); tot = 0
                for i, ft in flags.items():
                    val = eval_terms(ft, o); assert not (val and w < i); tot ^= val
                assert tot == (1 if w >= 2 else 0); cnt += 1
print(f"E2: {cnt} (group, chunk size, input) cases: every flag vanishes below its weight, and the flags sum to [weight >= 2] on weights <= r")

def build(r, coords, Bsz):
    if r == 0: return [(frozenset(), ())]
    m = r * Bsz; q = next_odd_prime(max(m, ceil(len(coords) / m)))
    groups = [coords[g::m] for g in range(m)]; assert all(len(g) <= q for g in groups)
    terms = []
    # graphs of polynomials of degree < r over GF(q): group g has abscissa g, its k-th coordinate ordinate k
    for coeffs in itertools.product(range(q), repeat=r):
        S = set()
        for g, grp in enumerate(groups):
            val = 0
            for c in reversed(coeffs): val = (val * g + c) % q
            if val < len(grp): S.add(grp[val])
        terms.append((frozenset(S), ()))
    big = [g for g in range(m) if len(groups[g]) >= 2]
    flags = {(g, i): flag_terms(groups[g], Bsz, i) for g in big for i in range(2, r + 1)}
    for k in range(1, len(big) + 1):
        if 2 * k > r: break
        for sel in itertools.combinations(big, k):
            for iv in itertools.product(range(2, r + 1), repeat=k):
                b = sum(iv)
                if b > r: continue
                rest = [c for g in range(m) if g not in sel for c in groups[g]]; sub = build(r - b, rest, Bsz)
                lists = [flags[(g, i)] for g, i in zip(sel, iv)]
                for combo in itertools.product(*lists):
                    S0 = frozenset().union(*[c[0] for c in combo]); f0 = tuple(x for c in combo for x in c[1])
                    for S1, f1 in sub: terms.append((S0 | S1, f0 + f1))
    return terms
print("E3")
for (N, Bsz, r) in ((18, 2, 2), (20, 2, 3), (13, 1, 3), (12, 1, 4), (14, 3, 3), (9, 1, 5)):
    terms = build(r, list(range(N)), Bsz); charge = sum(2 ** sum(i for _, i in f) for _, f in terms)
    assert all(len(S) <= r * Bsz and sum(i for _, i in f) <= r for S, f in terms)
    # evaluate on the ball with bitmasks
    tS = [sum(1 << c for c in S) for S, _ in terms]; tf = [[(sum(1 << c for c in ch), i) for ch, i in f] for _, f in terms]; pts = 0
    for w in range(r + 1):
        for ones in itertools.combinations(range(N), w):
            x = sum(1 << c for c in ones); v = 0
            for S, f in zip(tS, tf):
                if x & ~S: continue
                ok = 1
                for ch, i in f:
                    if comb(bin(x & ch).count("1"), i) % 2 == 0: ok = 0; break
                v ^= ok
            assert v == 1; pts += 1
    print(f"  N = {N}, B = {Bsz}, r = {r}: {len(terms)} terms; XOR = 1 on all {pts} inputs of weight <= {r}; |S| <= rB and degree <= r in every term; charge sum 2^d = {charge}")

print("E4")
R, h, t, Bsz = 22, 4, 2, 2
terms = build(t, list(range(R)), Bsz); tab = np.zeros(1 << R, dtype=np.uint8); charge = 0
for S, f in terms:
    d = sum(i for _, i in f); charge += 2 ** d; free = [c for c in range(R) if c not in S]; basis = [1 << c for c in S]
    need = h + d - len(S); assert need >= 0 and need * (t + 1) <= len(free)
    for k in range(need): basis.append(sum(1 << c for c in free[k * (t + 1):(k + 1) * (t + 1)]))
    for bits in range(1 << len(basis)):
        x = 0
        for k in range(len(basis)):
            if (bits >> k) & 1: x ^= basis[k]
        ok = 1
        for ch, i in f:
            if comb(sum((x >> c) & 1 for c in ch), i) % 2 == 0: ok = 0; break
        if ok: tab[x] ^= 1
supp = int(tab.sum()); idx = np.arange(1 << R); pc = np.zeros(1 << R, dtype=np.uint8)
for c in range(R): pc += ((idx >> c) & 1).astype(np.uint8)
assert tab[pc <= t].all()
a = tab.copy()
for i in range(R):
    a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
deg = int(pc[a.astype(bool)].max())
print(f"  R = {R}, h = {h}, t = {t}: {len(terms)} padded terms; the XOR equals 1 on the whole radius-{t} ball; ANF degree {deg} <= R - h = {R - h}; support {supp} <= 2^h * charge = {2 ** h * charge}")
assert deg <= R - h and supp <= 2 ** h * charge

print("E5")
def polymul(a, b, T):
    out = [0] * (T + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > T: break
                out[i + j] += x * y
    return out
def polypow(base, e, T):
    res = [1] + [0] * T
    while e:
        if e & 1: res = polymul(res, base, T)
        base = polymul(base, base, T); e >>= 1
    return res
for lg in (6, 7, 8, 9, 10):
    for n in (2 ** lg, 2 ** lg + 37):
        R = n ** 4; h = n * n - 2 * n; t = floor(n / log2(n)); Bn = h // t; rounding = 2 * n - 2 * t * log2(n)
        qs = {s: next_odd_prime(max(-(-R // (s * Bn)), s * Bn)) for s in range(1, t + 1)}
        cost = [1] + [0] * t
        for r in range(1, t + 1):
            q = qs[r]; m = r * Bn; L = -(-(-(-R // m)) // Bn)                      # chunks per group: ceil(ceil(R/m)/B)
            c = [0, 0] + [comb(L, i) * 2 ** i + alpha(i) * L * 2 ** i for i in range(2, r + 1)]; c[0] = 1
            W = polypow(c, m, r)
            cost[r] = q ** r + sum(W[b] * cost[r - b] for b in range(2, r + 1))
        tot = h + log2(cost[t]); main = h + t * log2(qs[t])
        print(f"  n = {n}: t = {t}, B = {Bn}, p = q_t = n^2 + {qs[t] - n * n}; rounding slack 2n - 2t log2 n = {rounding:.2f}; log2(2^h p^t) - n^2 = {main - n * n:+.2f}; "
              f"log2(support bound) - n^2 = {tot - n * n:+.2f}; Cost/p^t = {2 ** (log2(cost[t]) - t * log2(qs[t])):.4f}")
