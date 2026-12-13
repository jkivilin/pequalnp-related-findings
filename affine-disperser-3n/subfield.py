#!/usr/bin/env python3
"""Project 92 (self-contained; python3 -I subfield.py).  Why the field degree must be prime.
K = F2[X]/(p), deg p = k even, L the subfield with 2^(k/2) elements, phi = constant coefficient.
Family: F(x) = sum over t-subsets I of the r blocks of prod_{l in I} x_l^(2^(l+1)-1), f = phi(F).
Search for scalars a_l (or a_l = 0: block switched off) such that f is identically 0 on the linear space
W = prod_l a_l*L, of dimension (number of blocks kept)*k/2, and verify f = 0 on all of W by enumeration."""
import itertools, sys
def mk(p, k):
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> k & 1: a ^= p
        return r
    def pw(a, e):
        r = 1
        while e:
            if e & 1: r = mul(r, a)
            a = mul(a, a); e >>= 1
        return r
    return mul, pw
def run(p, k, r, t):
    mul, pw = mk(p, k); h = k // 2
    L = [y for y in range(1 << k) if pw(y, 1 << h) == y]
    assert len(L) == 1 << h
    e = [(1 << (l + 1)) - 1 for l in range(r)]
    # M = {beta : phi(beta*y) = 0 for all y in L}
    M = [b for b in range(1 << k) if all(mul(b, y) & 1 == 0 for y in L)]
    # classes modulo L^*: canonical representative = min of the coset
    Ls = [y for y in L if y]
    cls = {}
    for a in range(1, 1 << k):
        if a not in cls:
            co = [mul(a, y) for y in Ls]; m = min(co)
            for c in co: cls[c] = m
    best = None
    for g in sorted(set(cls.values())):
        if pw(g, t) not in M: continue                      # need g^t in M (M is closed under L)
        a = []
        for l in range(r):
            cand = [x for x in range(1, 1 << k) if cls[pw(x, e[l])] == cls[g]]
            a.append(cand[0] if cand else 0)
        kept = sum(1 for x in a if x)
        if best is None or kept > best[0]: best = (kept, g, a)
    if best is None:
        print(f"k={k} r={r} t={t}: no class g with g^t in M; nothing found"); return
    kept, g, a = best
    if kept < t:
        print(f"k={k} r={r} t={t}: only {kept} blocks can be kept, fewer than t; f is trivially 0 there"); return
    # verify by enumeration over W
    blocks = [[mul(al, y) for y in L] if al else [0] for al in a]
    bad = 0; cnt = 0
    for x in itertools.product(*blocks):
        z = [pw(x[l], e[l]) for l in range(r)]
        F = 0
        for I in itertools.combinations(range(r), t):
            m = 1
            for l in I: m = mul(m, z[l])
            F ^= m
        cnt += 1; bad += F & 1
    print(f"k={k} p={bin(p)} r={r} t={t}: |M|={len(M)}, scalars a={a}, blocks kept {kept} of {r}, "
          f"dim W = {kept*h} of n = {r*k}; points checked {cnt}, points with f=1: {bad}")
# p = x^6+x^3+1 (the trinomial with l = 1), x^4+x+1, x^8+x^4+x^3+x+1, x^10+x^3+1
for p, k, r, t in [(0b1001001, 6, 3, 2), (0b1001001, 6, 5, 2), (0b10011, 4, 3, 2), (0b10011, 4, 5, 3), (0b100011011, 8, 3, 2), (0b10000001001, 10, 3, 2)]:
    run(p, k, r, t)
