#!/usr/bin/env python3
"""GF(2^n) arithmetic on Python ints (bit i = coefficient of x^i), coordinates in an F2-basis."""
import random


def pmod(a, f):
    df = f.bit_length() - 1
    while a.bit_length() - 1 >= df:
        a ^= f << (a.bit_length() - 1 - df)
    return a


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def prime_factors(m):
    s, d = set(), 2
    while d * d <= m:
        while m % d == 0:
            s.add(d)
            m //= d
        d += 1
    if m > 1:
        s.add(m)
    return s


class GF:
    def __init__(self, n, f=None, seed=1):
        self.n = n
        self.f = f if f is not None else self.find_irreducible(n, seed)

    @staticmethod
    def is_irreducible(f):
        # Rabin: x^(2^n) = x mod f and gcd(x^(2^(n/p)) - x, f) = 1 for primes p | n
        n = f.bit_length() - 1

        def frob_pow(k):
            y = 2
            for _ in range(k):
                y = pmod(pmul(y, y), f)
            return y
        if frob_pow(n) != 2:
            return False
        for p in prime_factors(n):
            if pgcd(f, frob_pow(n // p) ^ 2) != 1:
                return False
        return True

    @classmethod
    def find_irreducible(cls, n, seed=1):
        # lowest-weight first: trinomials, then pentanomials, then random
        for k in range(1, n):
            f = (1 << n) | (1 << k) | 1
            if cls.is_irreducible(f):
                return f
        for a in range(1, n):
            for b in range(a + 1, n):
                for c in range(b + 1, n):
                    f = (1 << n) | (1 << c) | (1 << b) | (1 << a) | 1
                    if cls.is_irreducible(f):
                        return f
        rng = random.Random(seed)
        while True:
            f = (1 << n) | rng.getrandbits(n) | 1
            if cls.is_irreducible(f):
                return f

    def mul(self, a, b):
        return pmod(pmul(a, b), self.f)

    def sq(self, a):
        return self.mul(a, a)

    def pow(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            e >>= 1
        return r

    def inv(self, a):
        assert a
        return self.pow(a, (1 << self.n) - 2)

    def frob(self, a, k):
        for _ in range(k):
            a = self.sq(a)
        return a

    def degree(self, a):
        """degree over F2 of F2(a): least d | n with a^(2^d) = a"""
        for d in range(1, self.n + 1):
            if self.n % d == 0 and self.frob(a, d) == a:
                return d

    def subfield_generator(self, d):
        """an element of exact degree d (d | n)"""
        assert self.n % d == 0
        N = (1 << self.n) - 1
        M = N // ((1 << d) - 1)
        rng = random.Random(12345 + d)
        while True:
            g = self.pow(rng.getrandbits(self.n) | 1, M)
            if g and self.degree(g) == d:
                return g

    def subfield_basis(self, d, kind='poly'):
        """F2-basis of GF(2^d) inside the field: 1, g, ..., g^(d-1) (or a normal basis)"""
        g = self.subfield_generator(d)
        if kind == 'poly':
            out, x = [], 1
            for _ in range(d):
                out.append(x)
                x = self.mul(x, g)
            return out
        rng = random.Random(777 + d)
        N = (1 << self.n) - 1
        M = N // ((1 << d) - 1)
        while True:
            a = self.pow(rng.getrandbits(self.n) | 1, M)
            cand = [self.frob(a, k) for k in range(d)]
            if rank(cand) == d:
                return cand


def rank(vecs):
    piv = {}
    r = 0
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                r += 1
                break
    return r


class Coords:
    """coordinates of field elements in a basis u (list of ints)"""

    def __init__(self, u, n):
        self.n = n
        self.u = list(u)
        # reduced echelon with tracking: pivot bit -> (vector, combination mask)
        piv = {}
        for i, v in enumerate(u):
            m = 1 << i
            while v:
                h = v.bit_length() - 1
                if h in piv:
                    pv, pm = piv[h]
                    v ^= pv
                    m ^= pm
                else:
                    piv[h] = (v, m)
                    break
            if not v:
                raise ValueError("not a basis")
        self.piv = piv

    def __call__(self, x):
        m = 0
        while x:
            h = x.bit_length() - 1
            pv, pm = self.piv[h]
            x ^= pv
            m ^= pm
        return m  # bit k = coordinate on u_k
