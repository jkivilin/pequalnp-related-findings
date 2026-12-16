#!/usr/bin/env python3
# Independent check of 339 step 2: for three-prime n, directly compute
#   S(X) = sum over ordered (E,E') divisors of n, E,E' < X, {X,E,E'} pairwise non-dividing,
#          triangle rule (each prime: max exponent attained >= 2 times) of gcd(E,E')
# and compare S(X)/X with 2*Phi; report X with S(X) >= 2X.
import sys
from math import gcd
from fractions import Fraction as F

def fac(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def divisors(n):
    ds = [1]
    for p, e in fac(n).items():
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return sorted(ds)

def vp(x, p):
    k = 0
    while x % p == 0: x //= p; k += 1
    return k

def tri_ok(a, b, c, ps):
    for p in ps:
        x = sorted((vp(a, p), vp(b, p), vp(c, p)))
        if x[1] != x[2]: return False
    return True

def nd(a, b):
    return a % b != 0 and b % a != 0

def phi_direct(p, q, r, B=10**12):
    # float, direct triple enumeration of P/(QR) over all 6 assignments, truncated
    tot = 0.0
    for s, t, u in ((p, q, r), (p, r, q), (q, p, r), (q, r, p), (r, p, q), (r, q, p)):
        P = s
        while P <= B:
            Qs = []; Q = t
            while Q <= B * t:
                if Q > P: Qs.append(Q)
                Q *= t
            Rs = []; R = u
            while R <= B * u:
                if R > P: Rs.append(R)
                R *= u
            tot += P * sum(1.0 / Q for Q in Qs) * sum(1.0 / R for R in Rs)
            P *= s
    return tot / 2  # = Phi

def S_all(n):
    ps = sorted(fac(n)); ds = [d for d in divisors(n) if 1 < d < n]
    out = []
    for X in ds:
        tot = 0
        for E in ds:
            if E >= X or not nd(E, X): continue
            for E2 in ds:
                if E2 >= X or not nd(E2, X) or not nd(E, E2): continue
                if tri_ok(X, E, E2, ps): tot += gcd(E, E2)
        out.append((X, tot))
    return out

if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1:]]
    for n in ns:
        ps = tuple(sorted(fac(n)))
        ph = phi_direct(*ps)
        res = S_all(n)
        worst = max(F(t, X) for X, t in res)
        bad = [(X, t) for X, t in res if t >= 2 * X]
        viol = [(X, t) for X, t in res if t > 2 * ph * X + 1e-9]
        print("n=%d %s Phi~%.4f max S/X=%.4f (2Phi=%.4f) ineq-violations=%d  X with S>=2X: %s"
              % (n, fac(n), ph, float(worst), 2 * ph, len(viol), bad[:12] + (["..."] if len(bad) > 12 else [])))
