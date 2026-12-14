#!/usr/bin/env python3
"""Project 270 rung 14, card 43e51eb39810 (self-contained; python3 -I lines.py).
F = GF(q), q = 2^m; ell = a fixed F2-linear form on F with ell(1) = 1 (here: the lowest coordinate bit).
In characteristic 2 the multilinear extension of a Boolean table has coefficients in F2, so the code is spanned by
the words  w -> ell(prod_{i in S} w_i),  S a subset of the n variables.
(a) distance: exact minimum relative weight of the second half for tiny cases, against the bound (1/2)(1-1/q)^(n-1);
(b) the code restricted to a random line a + t*b (t in F): its dimension, against q (dimension q-1 means the only
    relation among the q bits is their parity);
(c) the same count predicted from exponents: number of e in [0, q-2] having a 2-power multiple mod q-1 that is <= n."""
import itertools, random
IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011}
def field(m):
    q = 1 << m; p = IRR[m]
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> m & 1: a ^= p
        return r
    return q, mul
def rank(rows):
    piv = {}; r = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; r += 1; break
    return r
def least_q(n):
    m = 1
    while (1 << m) <= n + 1: m += 1
    return m
print("(a) exact minimum relative weight over nonzero tables (second half only) vs the bound (1/2)(1-1/q)^(n-1)")
for n, m in [(1, 2), (2, 2), (2, 3), (3, 3)]:
    q, mul = field(m); pts = list(itertools.product(range(q), repeat=n))
    gens = []
    for S in range(1 << n):
        v = 0
        for idx, w in enumerate(pts):
            pr = 1
            for i in range(n):
                if S >> i & 1: pr = mul(pr, w[i])
            if pr & 1: v |= 1 << idx
        gens.append(v)
    best = None; worst = 0
    for mask in range(1, 1 << (1 << n)):
        v = 0
        for S in range(1 << n):
            if mask >> S & 1: v ^= gens[S]
        wt = bin(v).count("1")
        if mask != 1: worst = max(worst, wt)          # mask 1 is the constant table (all-ones word)
        best = wt if best is None else min(best, wt)
    print(f"    n={n} q={q}: min weight {best}/{q**n} = {best/q**n:.4f}, bound {(0.5*(1-1/q)**(n-1)):.4f}; "
          f"max weight of a non-constant word {worst/q**n:.4f}, bound {1-0.5*(1-1/q)**(n-1):.4f}")
def line_dim(n, m, rng, trials=5):
    q, mul = field(m); out = []
    for _ in range(trials):
        a = [rng.randrange(q) for _ in range(n)]; b = [rng.randrange(1, q) for _ in range(n)]
        # polynomial prod_{i in S}(a_i + t b_i) evaluated at all t, built incrementally over subsets (Gray-free DFS)
        rows = set()
        vals0 = [1] * q
        fac = [[a[i] ^ mul(t, b[i]) for t in range(q)] for i in range(n)]
        def rec(i, vals):
            if i == n:
                v = 0
                for t in range(q):
                    if vals[t] & 1: v |= 1 << t
                rows.add(v); return
            rec(i + 1, vals)
            rec(i + 1, [mul(vals[t], fac[i][t]) for t in range(q)])
        rec(0, vals0)
        out.append(rank(list(rows)))
    return q, out
def predicted(n, m):
    q = 1 << m; cnt = 0
    for e in range(q - 1):
        x = e; ok = False
        for _ in range(m):
            if x <= n: ok = True
            x = (2 * x) % (q - 1) if q > 2 else 0
        cnt += ok
    return cnt
rng = random.Random(3)
print("(b),(c) dimension of the code on random lines; base case q = least power of two > n+1")
for n in (2, 4, 5, 6, 8, 10, 12, 14):
    m = least_q(n); q, dims = line_dim(n, m, rng)
    print(f"    n={n:2d} q={q:3d}: dimensions on 5 random lines {dims}; q-1 = {q-1}; exponent count {predicted(n, m)}")
print("    variation q = least power of two >= 8n")
for n in (2, 4, 8, 12, 16):
    m = (8 * n - 1).bit_length(); q, dims = line_dim(n, m, rng, trials=3)
    print(f"    n={n:2d} q={q:3d}: dimensions on 3 random lines {dims}; q = {q}; exponent count {predicted(n, m)}")
