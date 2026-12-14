#!/usr/bin/env python3
"""Card 6be784f8be1c: the plain vote test with a good ratio d/h (side project 300). numpy only.

K = GF(2^k), h = 1, d = lam. vote(s, v) = 1 if tr(v/s) = 0 else 0.
test(x, v):  x not in {0, 1}  and  vote(x,v) + vote(x,v+lam) + vote(x+1,v) + vote(x+1,v+lam) >= 3.
Hand derivation: with kap(lam) = sum over x not in {0,1} of (-1)^tr(lam/(x^2+x)) (= Kloosterman sum - 1),
sig = 1 + (-1)^tr(lam), eps = 1 if tr(lam) = 0 else 0:
   N00 = (q - 2 - 2 sig + kap)/4,  N01 = N10 = (q - 2 - kap)/4,
   |S| = q (N00/4 + N01),   line count = N01 + q/4 - 1 - eps for slopes c not in {0, lam}.
So the test is valid iff  kap < -6 - 4 eps  and  3 q (N00/4 + N01) <= q^2.
For each k the script lists how many lam are valid, takes the smallest valid lam, and with --brute checks
the three requirements directly from the definition (invariance, density, every line over all a).
Usage: python3 -I simple.py KMIN KMAX [--brute]
"""
import sys, numpy as np
POLY = {4: 0x13, 5: 0x25, 6: 0x43, 7: 0x89, 8: 0x11D, 9: 0x211, 10: 0x409, 11: 0x805, 12: 0x1053, 13: 0x201B,
        14: 0x4443, 15: 0x8003, 16: 0x1100B, 17: 0x20009, 18: 0x40081, 19: 0x80027, 20: 0x100009}
def field(k):
    q = 1 << k; p = POLY[k]
    e = [0] * (q - 1); x = 1
    for i in range(q - 1):
        e[i] = x
        x <<= 1
        if x & q: x ^= p
    assert x == 1 and len(set(e)) == q - 1
    exp = np.zeros(2 * q, dtype=np.int64); log = np.zeros(q, dtype=np.int64)
    exp[:q - 1] = e; exp[q - 1:2 * q - 2] = e; log[exp[:q - 1]] = np.arange(q - 1)
    return q, exp, log
def run(k, brute):
    q, exp, log = field(k)
    def mul(a, b):
        r = exp[log[a] + log[b]]
        return np.where((a == 0) | (b == 0), 0, r)
    def inv(a): return np.where(a == 0, 0, exp[(q - 1 - log[a]) % (q - 1)])
    X = np.arange(q, dtype=np.int64)
    m = 0
    for i in range(k):
        y = np.int64(1 << i); t = 0
        for _ in range(k):
            t ^= int(y); y = mul(y, y)
        m |= t << i
    def tr(a):
        z = a & m
        for sh in (32, 16, 8, 4, 2, 1): z ^= z >> sh
        return z & 1
    T = tr(X)                                   # trace table
    s = (mul(X, X) ^ X)[2:]                     # x^2 + x for x not in {0,1}
    isv = inv(s)
    # kap(lam) for all lam: sum_x (-1)^tr(lam * isv[x]); count multiplicities of isv values first
    cnt = np.bincount(isv, minlength=q).astype(np.int64)
    w = np.nonzero(cnt)[0]
    kap = np.zeros(q, dtype=np.int64)
    for lam in range(1, q):
        kap[lam] = int(np.sum(cnt[w] * (1 - 2 * T[mul(np.full(len(w), lam, dtype=np.int64), w)])))
    valid = []
    for lam in range(1, q):
        sig = 2 if T[lam] == 0 else 0; eps = 1 if T[lam] == 0 else 0
        n00x4 = q - 2 - 2 * sig + kap[lam]; n01x4 = q - 2 - kap[lam]
        assert n00x4 % 4 == 0 and n01x4 % 4 == 0
        dens = 3 * q * (n00x4 + 4 * n01x4) <= 16 * q * q
        line = kap[lam] < -6 - 4 * eps
        if dens and line: valid.append(lam)
    print(f"k={k} q={q}: kap ranges over [{kap[1:].min()}, {kap[1:].max()}] (2 sqrt q = {2*q**0.5:.1f}); "
          f"valid lam: {len(valid)} of {q-1}" + (f"; smallest {valid[0]} with kap {kap[valid[0]]}, "
          f"tr(lam) = {T[valid[0]]}" if valid else ""), flush=True)
    if brute and valid:
        lam = valid[0]
        ix = inv(X); ix1 = inv(X ^ 1)
        def test_rows(xs, vs):
            a = T[mul(vs, ix[xs])]; a2 = T[mul(vs ^ lam, ix[xs])]
            b = T[mul(vs, ix1[xs])]; b2 = T[mul(vs ^ lam, ix1[xs])]
            return (xs > 1) & ((a == 0).astype(int) + (a2 == 0) + (b == 0) + (b2 == 0) >= 3)
        tot = 0; inv_ok = True
        for x in range(q):
            xs = np.full(q, x, dtype=np.int64)
            row = test_rows(xs, X)
            tot += int(row.sum())
            inv_ok &= bool(np.array_equal(row, test_rows(xs ^ 1, X)) and np.array_equal(row, row[X ^ lam]))
        least = q
        for a in range(q):
            c = int(mul(np.int64(a), np.int64(a))) ^ a
            least = min(least, int(test_rows(X, mul(np.full(q, c, dtype=np.int64), X)).sum()))
        print(f"   brute force with h = 1, d = {lam}: invariant under x+h and v+d: {inv_ok}; |S| = {tot}, "
              f"3|S| <= q^2: {3*tot <= q*q} (ratio {tot/q/q:.5f}); least line count over all a: {least} "
              f"> q/2 = {q//2}: {least > q//2}", flush=True)
a = [t for t in sys.argv[1:] if not t.startswith("--")]
for k in range(int(a[0]), int(a[1]) + 1): run(k, "--brute" in sys.argv)
