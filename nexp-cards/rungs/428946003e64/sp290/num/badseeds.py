#!/usr/bin/env python3
"""Bad-seed counts of the Frobenius condenser f -> (f^(h^i) mod E mod p)_{i<r'} over F2[X].

Polynomials over F2 are Python ints (bit j = coefficient of X^j). For given n, c, r', l the script lists
the monic irreducible p of degree l and reports, for S = c r':
  - D/l, the Moore-determinant bound of side project 278,
  - the bad count of random U, of U built from kernel vectors, of the best U found by hill climbing,
  - with --subfield: the bad count of U = F_(2^S) inside F_(2^n) (needs S | n).
Self-contained; run with python3 -I.
"""
import random, sys

def deg(a): return a.bit_length() - 1
def pmod(a, m):
    dm = deg(m)
    while a and deg(a) >= dm:
        a ^= m << (deg(a) - dm)
    return a
def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def mulmod(a, b, m): return pmod(pmul(a, b), m)
def pgcd(a, b):
    while b: a, b = b, pmod(a, b)
    return a
def powmod2k(a, k, m):
    for _ in range(k): a = mulmod(a, a, m)
    return a
def is_irred(p):
    d = deg(p)
    x = 2
    y = x
    for i in range(1, d // 2 + 1):
        y = mulmod(y, y, p)
        if pgcd(y ^ x, p) != 1: return False
    return True
def irreds(l): return [p for p in range(1 << l, 1 << (l + 1)) if p & 1 and is_irred(p)]
def find_E(n, rng, sparse=False):
    if sparse:
        for a in range(1, n):
            p = (1 << n) | (1 << a) | 1
            if is_irred(p): return p
    while True:
        p = (1 << n) | rng.getrandbits(n) | 1
        if is_irred(p): return p
def rank(vs):
    piv = {}
    r = 0
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; r += 1; break
    return r
def kernel(cols, nbits):
    """Basis of {x in F2^len(cols) : XOR of cols[j] over set bits j of x = 0}."""
    piv = {}
    ker = []
    for j, v in enumerate(cols):
        tag = 1 << j
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h][0]; tag ^= piv[h][1]
            else:
                piv[h] = (v, tag); break
        if not v: ker.append(tag)
    return ker

class Cond:
    def __init__(self, n, c, rp, l, E):
        self.n, self.c, self.rp, self.l, self.E = n, c, rp, l, E
        self.S = c * rp
        self.primes = irreds(l)
        # Frobenius blocks of the basis X^j
        blocks = []
        for j in range(n):
            f = 1 << j
            row = [f]
            for i in range(1, rp):
                f = powmod2k(f, c, E)
                row.append(f)
            blocks.append(row)
        # table[pi][j] = C_p(X^j) packed into rp*l bits
        self.table = []
        for p in self.primes:
            col = []
            for j in range(n):
                v = 0
                for i in range(rp):
                    v |= pmod(blocks[j][i], p) << (i * l)
                col.append(v)
            self.table.append(col)
        self.D = (n - 1) * sum(2 ** (e % c) for e in range(self.S))
    def image(self, pi, f):
        col = self.table[pi]; v = 0; j = 0
        while f:
            if f & 1: v ^= col[j]
            f >>= 1; j += 1
        return v
    def bad(self, U):
        cnt = 0
        for pi in range(len(self.primes)):
            if rank([self.image(pi, u) for u in U]) < len(U): cnt += 1
        return cnt
    def ker(self, pi): return kernel(self.table[pi], self.rp * self.l)

def randvec_in(basis, rng):
    v = 0
    while v == 0:
        v = 0
        for b in basis:
            if rng.getrandbits(1): v ^= b
    return v

def main():
    args = sys.argv[1:]
    sub = '--subfield' in args
    sparse = '--sparse' in args
    args = [a for a in args if not a.startswith('--')]
    n, c, rp, l, iters, seed = [int(a) for a in args]
    rng = random.Random(seed)
    E = find_E(n, rng, sparse)
    C = Cond(n, c, rp, l, E)
    S = C.S
    P = len(C.primes)
    print(f"n={n} c={c} r'={rp} l={l} S={S} out={rp*l} E={E:#x} seeds={P} D={C.D} D/l={C.D/l:.1f} "
          f"easy S*(ceil(n/out)-1)={S*(-(-n//(rp*l))-1)}")
    # random U
    rb = []
    for _ in range(20):
        while True:
            U = [rng.getrandbits(n) for _ in range(S)]
            if rank(U) == S: break
        rb.append(C.bad(U))
    print("random U: bad counts", sorted(rb))
    if sub:
        # U = {f : f^(2^S) = f}
        cols = []
        for j in range(n):
            f = 1 << j
            cols.append(powmod2k(f, S, E) ^ f)
        U = kernel(cols, n)
        print(f"subfield F_(2^{S}): dim {len(U)}, rank {rank(U)}, bad = {C.bad(U)}")
    # kernel-built U, then hill climbing with kernel moves and random moves
    kers = [C.ker(pi) for pi in range(P)]
    print("kernel dims: min", min(len(k) for k in kers), "max", max(len(k) for k in kers))
    best = -1; bestU = None
    for start in range(3):
        while True:
            U = [randvec_in(kers[rng.randrange(P)], rng) for _ in range(S)]
            if rank(U) == S: break
        cur = C.bad(U)
        if start == 0: print("kernel-built U: bad =", cur)
        for it in range(iters):
            j = rng.randrange(S)
            old = U[j]
            m = rng.random()
            if m < 0.6: U[j] = randvec_in(kers[rng.randrange(P)], rng)
            elif m < 0.8: U[j] = old ^ randvec_in(kers[rng.randrange(P)], rng)
            else: U[j] = old ^ (1 << rng.randrange(n))
            if rank(U) < S: U[j] = old; continue
            b = C.bad(U)
            if b >= cur: cur = b
            else: U[j] = old
        print(f"hill climb start {start}: bad = {cur}")
        if cur > best: best, bestU = cur, list(U)
    print(f"best bad count found = {best} of {P} seeds; D/l = {C.D/l:.1f}")
    print("best U:", [hex(u) for u in bestU])

main()
