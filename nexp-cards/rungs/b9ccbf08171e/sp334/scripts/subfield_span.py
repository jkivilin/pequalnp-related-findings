#!/usr/bin/env python3
"""dim over F2 of the F2-span of the subfields GF(2^d), d in D, inside GF(2^n).
Normal basis: GF(2^n) = F2[x]/(x^n - 1) as F2[Frobenius]-module, GF(2^d) = ker(x^d - 1), so the
sum is ker(lcm(x^d - 1)) and has dimension deg lcm_d (x^d - 1).  Computed two ways:
polynomial lcm over F2 (ints as bit-polynomials) and the cyclotomic formula
sum over odd e of phi(e) * max{2^v2(d) : d in D, e | d}."""
from math import gcd


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pdivmod(a, b):
    q = 0
    db = b.bit_length()
    while a and a.bit_length() >= db:
        s = a.bit_length() - db
        q ^= 1 << s
        a ^= b << s
    return q, a


def pgcd(a, b):
    while b:
        a, b = b, pdivmod(a, b)[1]
    return a


def plcm(a, b):
    return pdivmod(pmul(a, b), pgcd(a, b))[0]


def dim_span_poly(D):
    L = 1
    for d in D:
        L = plcm(L, (1 << d) | 1)
    return L.bit_length() - 1


def phi(m):
    r, x, p = m, m, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            r -= r // p
        p += 1
    if x > 1:
        r -= r // x
    return r


def v2(d):
    v = 0
    while d % 2 == 0:
        d //= 2
        v += 1
    return v


def dim_span(D):
    D = list(D)
    if not D:
        return 0
    odd = set()
    for d in D:
        o = d >> v2(d)
        for e in range(1, o + 1, 2):
            if o % e == 0:
                odd.add(e)
    tot = 0
    for e in odd:
        tot += phi(e) * max(1 << v2(d) for d in D if d % e == 0)
    return tot


if __name__ == '__main__':
    import random
    for _ in range(300):
        n = random.choice([12, 24, 30, 36, 60, 64, 72, 90, 120])
        divs = [d for d in range(1, n + 1) if n % d == 0]
        D = random.sample(divs, random.randint(1, min(5, len(divs))))
        assert dim_span(D) == dim_span_poly(D), (n, D)
    print("dim_span formula == polynomial lcm on 300 random divisor sets: OK")
    print("examples n=30: D={2,3,5}:", dim_span([2, 3, 5]), " D={6,10,15}:", dim_span([6, 10, 15]))
