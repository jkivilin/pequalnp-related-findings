#!/usr/bin/env python3
"""SP278 / card 428946003e64.  Check of Lemma T1 (Moore-PV condenser over F2[X]) at small sizes.

Setting: E irreducible of degree K, h = 2^c.  For f in F2[X]_{<K}:  f_i = f^(h^i) mod E  (i < r').
Seed = monic irreducible p of degree l (p != E).  C_p(f) = (f_i mod p)_{i<r'}  (r' * l bits, F2-linear).
Lemma T1: for an S-dim subspace U (S <= c r'), C_p fails to be injective on U for at most D/l primes p,
D = (K-1) * sum_{e<S} 2^(e mod c)  (<= r'(2^c - 1)(K - 1)).
Certificate: N'[e][j] = ((u_j)_{e div c})^(2^(e mod c)) (no reduction); det N' = Moore det mod E != 0, and every
bad p divides det N'.

This script (python3 -I t1check.py):
 1. random subspaces: checks det N' != 0, bad p => p | det N', and #bad <= D/l;
 2. adversarial hill climbing on U (maximise #bad) to see how close the degree bound D/l is to being attained.
Polynomials over F2 are Python ints (bit i = coefficient of X^i)."""
import random, sys

def deg(a): return a.bit_length() - 1
def pmod(a, m):
    dm = deg(m)
    while a and deg(a) >= dm: a ^= m << (deg(a) - dm)
    return a
def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def pmulmod(a, b, m): return pmod(pmul(a, b), m)
def ppowmod(a, e, m):
    r = 1; a = pmod(a, m)
    while e:
        if e & 1: r = pmulmod(r, a, m)
        a = pmulmod(a, a, m); e >>= 1
    return r
def irreducible(p):
    d = deg(p)
    if d <= 0: return False
    for q in range(2, 1 << (d // 2 + 1)):
        if deg(q) >= 1 and deg(q) <= d // 2 and pmod(p, q) == 0: return False
    return True
def irreducibles(l): return [p for p in range(1 << l, 1 << (l + 1)) if irreducible(p)]
def det_poly(M):
    """determinant over F2[X] by fraction-free elimination (Bareiss over the integral domain F2[X])."""
    M = [row[:] for row in M]; n = len(M); prev = 1; sign = 0
    for k in range(n - 1):
        piv = next((i for i in range(k, n) if M[i][k]), None)
        if piv is None: return 0
        if piv != k: M[k], M[piv] = M[piv], M[k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pmul(M[i][j], M[k][k]) ^ pmul(M[i][k], M[k][j])
                # exact division by prev
                q, r = pdivmod(num, prev)
                assert r == 0
                M[i][j] = q
            M[i][k] = 0
        prev = M[k][k]
    return M[n - 1][n - 1]
def pdivmod(a, b):
    q = 0; db = deg(b)
    while a and deg(a) >= db:
        s = deg(a) - db; q ^= 1 << s; a ^= b << s
    return q, a
def rank_F2(vecs):
    basis = []
    for v in vecs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)

def setup(K, c, rp, l):
    E = next(p for p in range(1 << K, 1 << (K + 1)) if irreducible(p))
    primes = [p for p in irreducibles(l) if p != E]
    h = 1 << c
    return E, primes, h

def outputs(f, E, h, rp, primes):
    fi = [ppowmod(f, h ** i, E) if f else 0 for i in range(rp)]
    return fi

def bad_primes(U, E, h, rp, primes, l):
    """U: list of basis polys. For each prime, C_p injective on U iff the r'l-bit images of the basis are independent."""
    imgs = [outputs(u, E, h, rp, primes) for u in U]
    bad = []
    for p in primes:
        vecs = []
        for fi in imgs:
            v = 0
            for i, g in enumerate(fi): v |= pmod(g, p) << (i * l)
            vecs.append(v)
        if rank_F2(vecs) < len(U): bad.append(p)
    return bad, imgs

def certificate(imgs, c, S):
    N = []
    for e in range(S):
        i, t = divmod(e, c)
        N.append([pmul_pow2(fi[i], t) for fi in imgs])
    return det_poly(N)
def pmul_pow2(g, t):
    for _ in range(t): g = pmul(g, g)
    return g

def D_bound(K, c, S): return (K - 1) * sum(1 << (e % c) for e in range(S))

def run(K, c, S, l, trials, climb_steps, rng):
    rp = -(-S // c)
    E, primes, h = setup(K, c, rp, l)
    D = D_bound(K, c, S)
    worst = 0; viol = 0; certfail = 0
    def rand_subspace():
        while True:
            U = [rng.randrange(1, 1 << K) for _ in range(S)]
            if rank_F2(U) == S: return U
    for _ in range(trials):
        U = rand_subspace()
        bad, imgs = bad_primes(U, E, h, rp, primes, l)
        cert = certificate(imgs, c, S)
        if cert == 0 or any(pmod(cert, p) for p in bad): certfail += 1
        if len(bad) > D // l: viol += 1
        worst = max(worst, len(bad))
    # adversarial hill climbing: maximise number of bad primes
    best = 0
    for _ in range(4):
        U = rand_subspace(); cur = len(bad_primes(U, E, h, rp, primes, l)[0])
        for _ in range(climb_steps):
            V = U[:]; j = rng.randrange(S); V[j] ^= 1 << rng.randrange(K)
            if rank_F2(V) < S: continue
            nb = len(bad_primes(V, E, h, rp, primes, l)[0])
            if nb >= cur: U, cur = V, nb
        best = max(best, cur)
    return dict(K=K, c=c, S=S, rp=rp, l=l, primes=len(primes), out_bits=rp * l, D=D, Dl=D // l,
                worst_random=worst, best_climb=best, violations=viol, certfail=certfail)

if __name__ == "__main__":
    rng = random.Random(278)
    cases = [(9, 1, 2, 3), (9, 2, 3, 3), (10, 2, 4, 4), (11, 2, 4, 4), (12, 3, 5, 5), (12, 2, 5, 4), (13, 3, 6, 5),
             (14, 2, 6, 5), (14, 3, 6, 6)]
    allok = True
    for K, c, S, l in cases:
        r = run(K, c, S, l, trials=300, climb_steps=400, rng=rng)
        allok &= r["violations"] == 0 and r["certfail"] == 0
        print(r, flush=True)
    print("T1 bound and certificate:", "OK in all cases" if allok else "FAILED")
