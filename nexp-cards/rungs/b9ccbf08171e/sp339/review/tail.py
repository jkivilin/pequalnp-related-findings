#!/usr/bin/env python3
# Check 339's hand tail bound: for p<q<r, r>200,
#   Phi <= [1.51(4+log2 r) + 2.02(log2 r + 2) + 3.03]/r
# against a float evaluation of Phi (sum to P < 1e40; tail < 1e-35).
import math, sys

def A(t, P):
    tk = t
    while tk <= P: tk *= t
    return (1.0 / tk) * t / (t - 1)

def phi(p, q, r):
    tot = 0.0
    for s, t, u in ((p, q, r), (q, p, r), (r, p, q)):
        P = s
        while P < 1e40:
            tot += P * A(t, P) * A(u, P)
            P *= s
    return tot

def bound(r):
    L = math.log2(r)
    return (1.51 * (4 + L) + 2.02 * (L + 2) + 3.03) / r

def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

R = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
PR = primes(R)
worst_ratio = 0; worst_phi = 0; arg = None; arg2 = None; cnt = 0
for k, r in enumerate(PR):
    if r < 200: continue
    b = bound(r)
    for j in range(k):
        q = PR[j]
        for i in range(j):
            p = PR[i]
            v = phi(p, q, r); cnt += 1
            if v / b > worst_ratio: worst_ratio = v / b; arg = (p, q, r)
            if v > worst_phi: worst_phi = v; arg2 = (p, q, r)
print("triples checked:", cnt, "max Phi/bound = %.4f at %s" % (worst_ratio, arg),
      "max Phi = %.4f at %s" % (worst_phi, arg2), "bound(211) = %.4f" % bound(211))
for r in (211, 1009, 10007, 100003):
    print("(2,3,%d) Phi=%.5f bound=%.5f" % (r, phi(2, 3, r), bound(r)))
