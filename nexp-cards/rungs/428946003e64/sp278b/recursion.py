#!/usr/bin/env python3
"""SP278 / card 428946003e64.  Audit of the condense+dualize recursion for binary pair rank dispersers.

F(n, s) = log2 of the family size for s x n binary matrices such that every pair of s-dim subspaces of F2^n has
a member injective on both.  Moves:
  duality      F(n, s) = F(n, n - s)            (kernel <-> row space, no cost)
  base         if s (n - s) <= C m: greedy / conditional expectations in 2^O(Cm) time, size 16 s (n-s) + 1
               (count.py: >= 8.3% of random W serve a pair; 2^(2 s (n-s)) pairs up to constants)
  condense     Lemma T1 with parameter c: r' = ceil(s/c), D = (n-1) sum_{e<s} 2^(e mod c),
               l minimal with I(l) > 2 D / l  (I(l) = number of monic irreducibles of degree l over F2),
               output b = r' l < n, cost log2 I(l), then F(b, s).
Variants: 'T1' as above; 'oneLogShaved' uses D = 2^c (n-1) (drops the r' = s/c factor), the hypothetical
improvement discussed in DONE.md.  Prints F(m, m/2) / log2(m)^2 and finite-difference slopes.
Run: python3 -I recursion.py"""
import math, sys
from functools import lru_cache

def mobius(n):
    res, p, x = 1, 2, n
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0: return 0
            res = -res
        p += 1
    if x > 1: res = -res
    return res
@lru_cache(None)
def I(l):  # number of monic irreducible polynomials of degree l over F2 (exact)
    return sum(mobius(d) * 2 ** (l // d) for d in range(1, l + 1) if l % d == 0) // l
def log2int(x): return x.bit_length() - 1 + math.log2(x / 2 ** (x.bit_length() - 1)) if x > 0 else -math.inf

def t1_step(n, s, c, variant):
    """one T1 condensing step on (n; s) with parameter c: returns (seed bits, output length b)."""
    rp = -(-s // c)
    if variant == "T1":
        D = (n - 1) * ((s // c) * ((1 << c) - 1) + (1 << (s % c)) - 1)
    else:  # oneLogShaved: hypothetical bad-seed count 2^c (n-1)
        D = (n - 1) * (1 << min(c, s))
    l = max(1, (2 * D).bit_length() - 3 * max(1, c).bit_length())
    while I(l) * l <= 2 * D: l += 1
    return math.log2(I(l)), rp * l

def run_policy(m, C, variant, alpha):
    """Greedy policy: at every level pick c whose output b = r' l is closest to (1 + alpha) s (b < n)."""
    n, s, total, levels = m, m // 2, 0.0, 0
    while True:
        if s > n - s: s = n - s
        if s == 0: return total, levels
        if s * (n - s) <= C * m:
            return total + math.log2(16 * s * (n - s) + 1), levels
        best = None
        top = 4 * (n.bit_length() + s.bit_length()) * 20
        cands = sorted({max(1, int(1.03 ** k)) for k in range(0, int(math.log(top, 1.03)) + 1)})
        for c in cands:
            seed, b = t1_step(n, s, c, variant)
            if b >= n or b < s: continue
            key = abs(b / s - 1 - alpha)
            if best is None or key < best[0]: best = (key, seed, b)
        if best is None: return math.inf, levels
        total += best[1]; n = best[2]; levels += 1

def best_over_alpha(m, C, variant):
    grid = [0.05 + 0.025 * i for i in range(38)]
    return min((run_policy(m, C, variant, a) + (a,) for a in grid), key=lambda t: t[0])

if __name__ == "__main__":
    print("idealised coefficient (3/8) * a(alpha)/log2(1/alpha):")
    for name, a in (("PV/T1  a=2(1+1/al)", lambda al: 2 * (1 + 1 / al)), ("one log shaved a=(1+1/al)", lambda al: 1 + 1 / al)):
        best = min((3 / 8 * a(al) / math.log2(1 / al), al) for al in [i / 1000 for i in range(20, 990)])
        print(f"  {name}: min {best[0]:.4f} at alpha = {best[1]:.3f}")
    for variant in ("T1", "oneLogShaved"):
        print(f"\nvariant {variant}: min over policies of log2 F(m, m/2), m = 2^L, base when s(n-s) <= 4m")
        prev = None
        for L in (32, 64, 128, 256, 512, 1024):
            val, levels, a = best_over_alpha(2 ** L, 4, variant)
            slope = "" if prev is None else f"  slope = {(val - prev[1]) / (L * L - prev[0] ** 2):.3f}"
            print(f"  L={L:5d} log2 size = {val:11.1f}  /L^2 = {val / L ** 2:.3f}  levels = {levels:3d}  alpha* = {a:.3f}{slope}", flush=True)
            prev = (L, val)
