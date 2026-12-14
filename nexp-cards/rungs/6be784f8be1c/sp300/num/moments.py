#!/usr/bin/env python3
"""Check of the two moment identities used in side project 300, for small k (pure Python).
kap(lam) = sum over x not in {0,1} of (-1)^tr(lam/(x^2+x)).  Claims: sum over lam != 0 of kap = -(q-2),
sum of kap^2 = q^2 - 4, and |kap| <= 2 sqrt(q) + 1."""
POLY = {4: 0x13, 5: 0x25, 6: 0x43, 7: 0x89, 8: 0x11D, 9: 0x211, 10: 0x409}
for k in range(4, 11):
    q = 1 << k; p = POLY[k]
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            a <<= 1
            if a & q: a ^= p
            b >>= 1
        return r
    def tr(a):
        t = 0; y = a
        for _ in range(k):
            t ^= y; y = mul(y, y)
        return t
    T = [tr(a) for a in range(q)]
    inv = [0] * q
    for a in range(1, q):
        y = a
        for _ in range(k - 2): y = mul(mul(y, y), a)      # a^(2^(k-1)-1)
        inv[a] = mul(y, y)                                # a^(2^k-2)
        assert mul(a, inv[a]) == 1
    isv = [inv[mul(x, x) ^ x] for x in range(2, q)]
    kap = [sum(1 - 2 * T[mul(lam, y)] for y in isv) for lam in range(1, q)]
    print(f"k={k}: sum kap = {sum(kap)} (claim {-(q-2)}), sum kap^2 = {sum(v*v for v in kap)} (claim {q*q-4}), "
          f"max |kap| = {max(abs(v) for v in kap)} <= 2 sqrt q + 1 = {2*q**0.5+1:.2f}, min kap = {min(kap)}")
