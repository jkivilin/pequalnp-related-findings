#!/usr/bin/env python3
"""python3 -I sparse.py: R(t) in the polynomial basis for sparse multipliers t = x^a1 + ... + x^ak (k terms,
exponents drawn from [1, n-1]), n = 12..24, to see whether R grows exponentially in n for fixed k (then the number
of t with R >= n^c is at least about C(n, k) for k ~ log n: quasi-polynomial, not polynomial). Needs bin/rpoly.
The modulus is the lexicographically first irreducible trinomial or pentanomial (checked by Rabin's test)."""
import os, subprocess, random, math, statistics
HERE = os.path.dirname(os.path.abspath(__file__))
def pmod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm: a ^= m << (a.bit_length() - 1 - dm)
    return a
def pmul(a, b, m):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> (m.bit_length() - 1): a ^= m
    return r
def pgcd(a, b):
    while b: a, b = b, pmod(a, b)
    return a
def irreducible(m):
    n = m.bit_length() - 1
    def xpow2(k):       # x^(2^k) mod m
        r = 2
        for _ in range(k): r = pmul(r, r, m)
        return r
    if xpow2(n) != 2: return False
    for p in set(f for f in range(2, n + 1) if n % f == 0 and all(f % d for d in range(2, f))):
        if pgcd(xpow2(n // p) ^ 2, m) != 1: return False
    return True
def find_poly(n):
    for k in range(1, n):
        m = (1 << n) | (1 << k) | 1
        if irreducible(m): return m
    for a in range(1, n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                m = (1 << n) | (1 << c) | (1 << b) | (1 << a) | 1
                if irreducible(m): return m
rng = random.Random(77)
print("k-sparse t = x^a1 + ... + x^ak, exponents uniform distinct in [1, n-1]; 12 samples per (n, k): median, min, max of R(t)")
for n in [12, 14, 16, 18, 20, 22, 24]:
    m = find_poly(n)
    line = "n=%2d P=%s:" % (n, hex(m))
    for k in [1, 2, 3, 4, 6]:
        ts = []
        for _ in range(12):
            ex = rng.sample(range(1, n), k); ts.append(sum(1 << e for e in ex))
        out = subprocess.run([os.path.join(HERE, "bin", "rpoly"), str(n), hex(m)] + ["%x" % t for t in ts], capture_output=True, text=True, check=True).stdout
        R = [float(l.split()[1]) for l in out.split("\n") if l.strip()]
        line += "  k=%d: %.2f [%.2f, %.2f]" % (k, statistics.median(R), min(R), max(R))
    print(line, flush=True)
