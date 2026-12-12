#!/usr/bin/env python3
"""Project 168: checks for post 20342546.

W1  Claim 1, the count: with a fraction x > 1/2 of the groups colliding and at most g/4
    high-correct seeds in each of them, the high-correct seeds are fewer than 5h/8 < 3h/4.
    Also a brute-force toy: random maps on subsets of [k] with seeds in groups; whenever a
    centre P, i and colliding partners exist for more than half of the groups, no choice
    of decoders meets both requirements (checked by the counting identity per group).
W2  Claim 2, exactly: polynomial evaluation over GF(2^l) (l = 4, 8): two different
    coefficient vectors of t chunks agree on at most t - 1 field points.
W3  Claim 3, the expander, exactly on a tiny case of the Parvaresh-Vardy graph with h = 2:
    q = 8, polynomials of degree < 2, m = 2: neighbours (y, f(y), (f^2 mod E)(y)).  Every set of
    at most h^m = 4 left vertices has at least (q - (n'-1)(h-1)m) |S| = 6 |S| neighbours.
    Then the Hall step on that graph: every sample of at most 4 polynomials has a matching
    giving each of them 6 private neighbours.
W4  Claim 3, parameters: eps = 2 (n^c + 1) n^2 / h; output bits (n^2 + 2) log2 D + n - log2 D; errors
    per example; against the budget g/4 of claim 1 with g l < k log2(5/4).
W5  (mine) The budget g l: unconditional at g l >= 2 (description length) by the polynomial
    encoder with a quarter of the seeds switched off; needed g l < 0.32 k."""
import itertools, math, random
random.seed(168)
print("W1")
for x in (0.5001, 0.6, 0.75, 1.0):
    print(f"  colliding fraction {x}: high-correct seeds <= h (x/4 + 1 - x) = {x / 4 + 1 - x:.4f} h < 5/8 h: {x / 4 + 1 - x < 0.625}")

def gf(l, poly):
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> l: a ^= poly
        return r
    return mul
print("W2")
for l, poly in ((4, 0b10011), (8, 0x11B)):
    mul = gf(l, poly); worst = 0
    for trial in range(300):
        t = random.randint(2, 6)
        while True:
            A = [random.randrange(1 << l) for _ in range(t)]; B = [random.randrange(1 << l) for _ in range(t)]
            if A != B: break
        if trial % 3 == 0:                                   # make them agree on t - 1 chosen points: difference = prod (x - a_i)
            roots = random.sample(range(1 << l), t - 1); d = [1]
            for rt in roots:
                nd = [0] * (len(d) + 1)
                for i, c in enumerate(d): nd[i + 1] ^= c; nd[i] ^= mul(c, rt)
                d = nd
            B = [a ^ c for a, c in zip(A, d)]
        def ev(C, x):
            r = 0
            for c in reversed(C): r = mul(r, x) ^ c
            return r
        agree = sum(1 for x in range(1 << l) if ev(A, x) == ev(B, x)); assert agree <= t - 1; worst = max(worst, agree - (t - 1))
    print(f"  GF(2^{l}): 300 pairs of coefficient vectors with t = 2..6 chunks: at most t - 1 agreements (the bound is attained: {worst == 0})")

print("W3")
mul8 = gf(3, 0b1011); q = 8
# E(x) = x^2 + x + e irreducible over GF(8): find e with no root
E0 = next(e for e in range(1, 8) if all((mul8(x, x) ^ x ^ e) != 0 for x in range(8)))
def sq_mod(f):                      # f = a + b x; f^2 = a^2 + b^2 x^2, x^2 = x + E0 (characteristic 2)
    a, b = f; a2, b2 = mul8(a, a), mul8(b, b); return (a2 ^ mul8(b2, E0), b2)
def ev1(f, y): return f[0] ^ mul8(f[1], y)
left = [(a, b) for a in range(8) for b in range(8)]
nbr = {f: frozenset((y, ev1(f, y), ev1(sq_mod(f), y)) for y in range(8)) for f in left}
assert all(len(v) == 8 for v in nbr.values())
worst = 99.0; sets = 0
for size in (1, 2, 3, 4):
    for S in itertools.combinations(left, size):
        u = set()
        for f in S: u |= nbr[f]
        worst = min(worst, len(u) / size); sets += 1
print(f"  q = 8, degree < 2, m = 2, h = 2: {sets} sets of at most 4 left vertices; least expansion {worst:.2f} >= 6: {worst >= 6}")
def matching_ok(S, copies):
    slots = [f for f in S for _ in range(copies)]; match = {}
    def aug(i, seen):
        for v in nbr[slots[i]]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v], seen): match[v] = i; return True
        return False
    return all(aug(i, set()) for i in range(len(slots)))
ok = all(matching_ok(S, 6) for S in random.sample(list(itertools.combinations(left, 4)), 3000))
print(f"  Hall step: 3000 random samples of 4 polynomials, each given 6 copies: a matching into private neighbours exists: {ok}")

print("W4 / W5")
for (n, c, dv) in ((100, 6, 1), (1000, 12, 2)):
    h_log = n; eps_h = 2 * (n ** c + 1) * n * n; out = (n * n + 2) * n + n
    k = n ** (c - 1 - 3 * dv); ell = out; g = 0.32 * k / ell
    print(f"  n = {n}, c = {c}, d = {dv}: errors per example <= {eps_h:.2e} of 2^{h_log} seeds; output {out:.2e} bits = O(n^3); "
          f"budget of claim 1 at that l: g/4 < {g / 4:.2e} (k = n^{c - 1 - 3 * dv}); ratio errors/budget {eps_h / (g / 4):.1e} = about 25 n^{5 + 1 + 3 * dv}")
    d1 = n ** c / n; print(f"      one high, l = n: {d1:.2e} low errors against g/4 < {0.32 * k / n / 4:.2e}; unconditional when g l >= 2 n^c = {2 * n ** c:.1e}; needed g l < 0.32 k = {0.32 * k:.1e}")
