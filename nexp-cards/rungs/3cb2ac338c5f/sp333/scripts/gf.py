"""Exact evaluator for the pattern count P(B, I) of card 3cb2ac338c5f.

K = GF(2^n) as n-bit ints modulo an irreducible polynomial.  B = list of n
F2-independent field elements, I = set of m = n/2 indices, U = span(e_i, i in I).
J(d) = {j : d e_j in U}; P(B, I) = number of distinct J(d) with |J(d)| = m.
"""
import itertools

IRRED = {2: 0b111, 4: 0x13, 6: 0x43, 8: 0x11D, 10: 0x409, 12: 0x1053,
         14: 0x402B, 16: 0x1002D}


def mul(a, b, n, poly):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> n:
            a ^= poly
    return r


def power(a, e, n, poly):
    r = 1
    while e:
        if e & 1:
            r = mul(r, a, n, poly)
        a = mul(a, a, n, poly)
        e >>= 1
    return r


def inv(a, n, poly):
    return power(a, (1 << n) - 2, n, poly)


def is_irreducible(poly, n):
    # x^(2^n) = x mod poly and gcd conditions for prime divisors of n
    def pmod(a, p):
        dp = p.bit_length() - 1
        while a and a.bit_length() - 1 >= dp:
            a ^= p << (a.bit_length() - 1 - dp)
        return a

    def pmul(a, b, p):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a = pmod(a << 1, p)
        return r

    def pgcd(a, b):
        while b:
            # polynomial remainder
            while a and a.bit_length() >= b.bit_length():
                a ^= b << (a.bit_length() - b.bit_length())
            a, b = b, a
        return a

    def frob_k(k):
        x = 2
        for _ in range(k):
            x = pmul(x, x, poly)
        return x

    if frob_k(n) != 2:
        return False
    for q in set(p for p in range(2, n + 1) if n % p == 0 and all(p % r for r in range(2, p))):
        if pgcd(poly, frob_k(n // q) ^ 2) != 1:
            return False
    return True


class Basis:
    """Coordinates w.r.t. an F2-basis via Gaussian elimination."""

    def __init__(self, elems, n):
        self.n = n
        self.e = list(elems)
        # rows: (vector, coordinate mask) reduced echelon
        piv = {}
        for j, v in enumerate(self.e):
            c = 1 << j
            for b in sorted(piv, reverse=True):
                if v >> b & 1:
                    pv, pc = piv[b]
                    v ^= pv
                    c ^= pc
            if v == 0:
                raise ValueError("dependent")
            hb = v.bit_length() - 1
            # reduce others
            for b in list(piv):
                pv, pc = piv[b]
                if pv >> hb & 1:
                    piv[b] = (pv ^ v, pc ^ c)
            piv[hb] = (v, c)
        self.piv = piv

    def coords(self, x):
        c = 0
        for b, (pv, pc) in self.piv.items():
            if x >> b & 1:
                c ^= pc
        return c


def independent(elems):
    piv = {}
    for v in elems:
        while v:
            hb = v.bit_length() - 1
            if hb in piv:
                v ^= piv[hb]
            else:
                piv[hb] = v
                break
        if v == 0:
            return False
    return True


def support_table(B, n, poly):
    """sup[d][j] = coordinate support (bitmask over basis indices) of d*e_j."""
    bas = Basis(B, n)
    return [[bas.coords(mul(d, e, n, poly)) for e in B] if d else None
            for d in range(1 << n)]


def patterns(B, I, n, poly, sup=None):
    """Set of J(d) (as bitmasks) with |J(d)| = m, for U = span(e_i, i in I)."""
    m = n // 2
    Imask = sum(1 << i for i in I) if not isinstance(I, int) else I
    if sup is None:
        sup = support_table(B, n, poly)
    out = set()
    for d in range(1, 1 << n):
        J = 0
        for j, s in enumerate(sup[d]):
            if s & ~Imask == 0:
                J |= 1 << j
        if bin(J).count("1") == m:
            out.add(J)
    return out


def classes(B, n, poly, sup=None):
    """Partition of all m-subsets of indices into classes J ~ J' iff V_J' in K* V_J.
    P(B, I) is the size of the class of I."""
    m = n // 2
    if sup is None:
        sup = support_table(B, n, poly)
    subsets = [sum(1 << i for i in c) for c in itertools.combinations(range(n), m)]
    parent = {s: s for s in subsets}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for d in range(1, 1 << n):
        row = sup[d]
        for J in subsets:
            u = 0
            jj = J
            while jj:
                j = (jj & -jj).bit_length() - 1
                u |= row[j]
                jj &= jj - 1
            if bin(u).count("1") == m:
                a, b = find(J), find(u)
                if a != b:
                    parent[a] = b
    cl = {}
    for s in subsets:
        cl.setdefault(find(s), []).append(s)
    return list(cl.values())
