#!/usr/bin/env python3
"""Self-contained (python3 -I gen_model.py K POLY). Builds GF(2^K) = F2[x]/(POLY) (POLY as a bit mask,
x must be primitive), its Zech logarithm table, and kap for every ratio g^e; prints the table packed as one
number (base 2^K digits, digit n = 2^K - 1 means "no value") and the ratios with -c_hi <= kap <= -11."""
import sys
K = int(sys.argv[1]); POLY = int(sys.argv[2], 0); q = 1 << K; n = q - 1
exp = [1] * n; 
for i in range(1, n):
    v = exp[i-1] << 1
    if v & q: v ^= POLY
    exp[i] = v
assert len(set(exp)) == n, "x is not primitive"
log = {v: i for i, v in enumerate(exp)}
zech = [n] + [log[1 ^ exp[d]] for d in range(1, n)]           # 1 + g^d = g^zech[d]; zech[0] = none
def mul(a, b): return 0 if a == 0 or b == 0 else exp[(log[a] + log[b]) % n]
def inv(a): return exp[(-log[a]) % n]
def tr(z):
    s = 0
    for _ in range(K): s ^= z; z = mul(z, z)
    assert s in (0, 1); return s
def kap(lam): return sum(1 if tr(mul(lam, inv(x)) ^ mul(lam, inv(x ^ 1))) == 0 else -1 for x in range(2, q))
big = sum(z << (K * d) for d, z in enumerate(zech))
lo = -((q + 30) // 9)
good = [(e, kap(exp[e])) for e in range(n)]
good = [(e, c) for e, c in good if lo <= c <= -11]
print("K", K, "n", n, "window", lo, -11, "good ratios", len(good), "first", good[:5])
print("BIG", big)
