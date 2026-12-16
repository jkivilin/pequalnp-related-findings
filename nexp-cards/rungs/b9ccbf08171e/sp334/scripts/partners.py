#!/usr/bin/env python3
"""Part B (card d27e8d788736): exact rank-one partner counts per centre.

K = GF(2^n), basis e_1..e_n; for a of weight n/2 (a = 1_S, S its support),
P_a(t) = a^(-1) * pi_S(a t), pi_S = coordinate projection onto span(e_i : i in S).
For all ordered pairs (a, b) of weight-n/2 elements: rank(P_a + P_b) over F2; rank-one pairs are
split into common image (a^(-1) U_S = b^(-1) U_T) and common kernel (a^(-1) U_{S^c} = b^(-1) U_{T^c}).
Bases: polynomial, type-I normal (n+1 prime, 2 primitive mod n+1), the side-project-333
partial-fraction basis for the best divisor E (re-implemented here), random.
Usage: python3 -I partners.py N [--rand R]
"""
import sys, os, random
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf2n import GF, Coords, rank, pmul, pmod  # noqa


def mat_rank(cols):
    return rank([c for c in cols if c])


def span_key(vecs):
    """canonical form of a subspace: reduced echelon basis as a sorted tuple"""
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    for h in sorted(piv):
        for h2 in piv:
            if h2 != h and (piv[h2] >> h) & 1:
                piv[h2] ^= piv[h]
    return tuple(sorted(piv.values()))


def analyse(F, u, label):
    n = F.n
    m = n // 2
    co = Coords(u, n)
    elems = []
    for S in combinations(range(n), m):
        a = 0
        for s in S:
            a ^= u[s]
        Smask = sum(1 << s for s in S)
        ainv = F.inv(a)
        # columns of P_a in basis coordinates: P_a(u_k) = ainv * pi_S(a u_k)
        cols = []
        for k in range(n):
            c = co(F.mul(a, u[k])) & Smask
            v = 0
            mm = c
            while mm:
                s = (mm & -mm).bit_length() - 1
                mm &= mm - 1
                v ^= u[s]
            cols.append(co(F.mul(ainv, v)))
        img = span_key([F.mul(ainv, u[s]) for s in S])
        ker = span_key([F.mul(ainv, u[s]) for s in range(n) if s not in S])
        elems.append((S, cols, img, ker))
    N = len(elems)
    per_centre = []
    tot_img = tot_ker = 0
    for x in range(N):
        cx = elems[x][1]
        ci = ck = 0
        for y in range(N):
            if x == y:
                continue
            cy = elems[y][1]
            r = mat_rank([p ^ q for p, q in zip(cx, cy)])
            if r == 1:
                if elems[x][2] == elems[y][2]:
                    ci += 1
                elif elems[x][3] == elems[y][3]:
                    ck += 1
                else:
                    raise AssertionError("rank one without common image or kernel")
        per_centre.append((ci, ck))
        tot_img += ci
        tot_ker += ck
    tot = [a + b for a, b in per_centre]
    print(f"{label}: centres {N}  pairs total {sum(tot)} (image {tot_img}, kernel {tot_ker})"
          f"  max/centre {max(tot)} (image {max(a for a, b in per_centre)}, kernel {max(b for a, b in per_centre)})"
          f"  avg/centre {sum(tot) / N:.3f}  total/2^n {sum(tot) / 2 ** n:.3f}", flush=True)
    return per_centre


def poly_basis(F):
    return [1 << i for i in range(F.n)]


def type1_normal(F):
    n = F.n
    p = n + 1
    if any(p % d == 0 for d in range(2, int(p ** 0.5) + 1)):
        return None
    o, x = 1, 2 % p
    while x != 1:
        x = x * 2 % p
        o += 1
    if o != n:
        return None
    # beta = primitive (n+1)-th root of unity; normal basis beta^(2^k) = {beta^i : i = 1..n}
    N = (1 << n) - 1
    rng = random.Random(5)
    while True:
        g = F.pow(rng.getrandbits(n) | 1, N // p)
        if g != 1 and g != 0:
            break
    return [F.pow(g, i) for i in range(1, n + 1)]


def irreducibles(deg):
    out = []
    for f in range(1 << deg, 1 << (deg + 1)):
        if f & 1 == 0 and deg > 1:
            continue
        if GF.is_irreducible(f) if deg > 1 else True:
            out.append(f)
    return out


def best_divisor(n):
    """the side-project-333 divisor E = R*inf + sum a_i p_i maximising D(E); places of degree <= 3"""
    places = [('inf', 1)] + [(f, f.bit_length() - 1) for d in (1, 2, 3) for f in irreducibles(d)]
    m = n // 2
    best = None

    def D(mult):
        # number of (b_i) with 0 <= b_i <= a_i and sum b_i d_i = m
        cnt = {0: 1}
        for (pl, d), a in zip(places, mult):
            new = {}
            for s, c in cnt.items():
                for b in range(a + 1):
                    t = s + b * d
                    if t <= m:
                        new[t] = new.get(t, 0) + c
            cnt = new
        return cnt.get(m, 0)

    def rec(i, left, mult):
        nonlocal best
        if i == len(places):
            if left == 0:
                v = D(mult)
                if best is None or v > best[0]:
                    best = (v, list(mult))
            return
        d = places[i][1]
        for a in range(left // d + 1):
            mult.append(a)
            rec(i + 1, left - a * d, mult)
            mult.pop()
    rec(0, n, [])
    return best, places


def partial_fraction_basis(F, places, mult):
    """x^r (r < R) and x^r / p(x)^c (r < deg p, 1 <= c <= a_p), x = class of x in F2[x]/(f)"""
    u = []
    for (pl, d), a in zip(places, mult):
        if a == 0:
            continue
        if pl == 'inf':
            for r in range(a):
                u.append(1 << r if r < F.n else F.pow(2, r))
        else:
            pv = 0  # evaluate p at x
            for i in range(pl.bit_length()):
                if (pl >> i) & 1:
                    pv ^= F.pow(2, i)
            pinv = F.inv(pv)
            for c in range(1, a + 1):
                for r in range(d):
                    u.append(F.mul(F.pow(2, r), F.pow(pinv, c)))
    return u


def main():
    n = int(sys.argv[1])
    R = 3
    if '--rand' in sys.argv:
        R = int(sys.argv[sys.argv.index('--rand') + 1])
    F = GF(n)
    print(f"# n={n} modulus=0x{F.f:x}; centres = C(n,n/2) elements of weight n/2", flush=True)
    analyse(F, poly_basis(F), "polynomial")
    t1 = type1_normal(F)
    if t1 and rank(t1) == n:
        analyse(F, t1, "type-I normal")
    (v, mult), places = best_divisor(n)
    u = partial_fraction_basis(F, places, mult)
    desc = ' + '.join(f"{a}*{'inf' if pl == 'inf' else bin(pl)[2:]}" for (pl, d), a in zip(places, mult) if a)
    if rank(u) == n:
        analyse(F, u, f"partial-fraction (333) E = {desc}, D(E) = {v}")
    rng = random.Random(1000 + n)
    for r in range(R):
        while True:
            u = [rng.getrandbits(n) for _ in range(n)]
            if rank(u) == n:
                break
        analyse(F, u, f"random #{r}")


if __name__ == '__main__':
    main()
