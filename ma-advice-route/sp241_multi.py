#!/usr/bin/env python3
"""Side project 241, items (8), (9): constructions and exponents.

C1 telescoping identity, symbolic (sympy), r = 1..6.
C2 20353044 multi-block construction, brute force (n = 12, 14): symplectic
   coordinates make each group IP equal to C(|z|,2) mod 2 (+const); central
   window interpolants P_i; T + R*prod(F_i - P_i) = F; error set = intersection
   of tails; each term has integer per-fiber coefficients of degree <= d in its
   block; bit version integral after halving.
C3 20353119 constructions, brute force: (a) exact agreement, one block
   (first bits = block, partner bits = addresses); (b) r = 2 blocks with a
   partner-weight mask: T = m*F, ||T||_inf = 1, MSE = Pr[discard].
C4 S_K ~ S_(2h)/2 exactly (h <= 40).
C5 exponents: per-u two-ball probability vs C(p); thresholds; inequalities;
   finite-h consistency of the constructions with the lower bounds (exact).
"""
import sys
import math
import random
import itertools
from fractions import Fraction
from math import comb
import numpy as np

def PC(a):
    return np.bitwise_count(a).astype(np.int64)


def H2(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def g(x):
    return 1 - H2(0.5 - x)


def binom_gen(x, j):
    num = 1
    for i in range(j):
        num *= (x - i)
    return num // math.factorial(j)


def newton(vals):
    out, cur = [], list(vals)
    while cur:
        out.append(cur[0])
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    return out


def C1(log):
    import sympy as sp
    for r in range(1, 7):
        F = sp.symbols(f"F1:{r + 1}")
        P = sp.symbols(f"P1:{r + 1}")
        lhs = sp.prod(F) - sp.prod([F[i] - P[i] for i in range(r)])
        rhs = sum(P[j] * sp.prod([F[i] - P[i] for i in range(j)]) * sp.prod(F[j + 1:]) for j in range(r))
        assert sp.expand(lhs - rhs) == 0
    log("C1 PASS: prod F - prod (F-P) = sum_j P_j prod_{i<j}(F_i-P_i) prod_{i>j} F_i, r = 1..6 (sympy)")


# ---------- symplectic coordinates for q(z) = C(|z|,2) mod 2 on h bits ----------
def Bq(x, y, h):
    # polar of sum_{i<j} z_i z_j: B(x,y) = |x||y| - <x,y> mod 2
    return (bin(x).count("1") * bin(y).count("1") - bin(x & y).count("1")) & 1


def qz(z):
    k = bin(z).count("1")
    return (k * (k - 1) // 2) & 1


def symplectic_coords(h):
    """Return (Phi columns e1,f1,...,t) with q(Phi y + t) = IP(y) + q(t)."""
    rest = [1 << i for i in range(h)]
    basis = []
    while rest:
        e = rest.pop(0)
        fi = next(i for i, v in enumerate(rest) if Bq(e, v, h))
        f = rest.pop(fi)
        basis += [e, f]
        new = []
        for v in rest:
            v2 = v ^ (f if Bq(v, e, h) else 0) ^ (e if Bq(v, f, h) else 0)
            new.append(v2)
        rest = new
    # check symplectic
    k = h // 2
    for i in range(h):
        for j in range(h):
            want = 1 if (i // 2 == j // 2 and i != j) else 0
            assert Bq(basis[i], basis[j], h) == want
    def Phi(y):
        z = 0
        for i in range(h):
            if y >> i & 1:
                z ^= basis[i]
        return z
    # linear part l(y) = sum_i y_i q(basis_i); find t with B(Phi y, t) = l(y) for all y
    for t in range(1 << h):
        if all(Bq(basis[i], t, h) == qz(basis[i]) for i in range(h)):
            break
    ip = lambda y: sum((y >> (2 * i) & 1) & (y >> (2 * i + 1) & 1) for i in range(k)) & 1
    for y in range(1 << h):
        assert qz(Phi(y) ^ t) == ip(y) ^ qz(t)
    return Phi, t


def window_poly(target, lo, hi, d):
    """Integer poly of degree <= d in k matching target(k) on the central d+1 values of [lo,hi]."""
    span = hi - lo
    if d >= span:
        k0, dd = lo, span
    else:
        k0, dd = lo + (span - d) // 2, d
    delta = newton([target(k) for k in range(k0, k0 + dd + 1)])
    return (lambda k: sum(dj * binom_gen(k - k0, j) for j, dj in enumerate(delta))), k0, k0 + dd


def moebius_ok(vals, h, d):
    """vals: array (fibers, 2^h) of Python ints; integer multilinear coefficients of degree <= d."""
    c = vals.copy()
    us = np.arange(1 << h)
    for i in range(h):
        sel = (us >> i) & 1 == 1
        c[:, sel] = c[:, sel] - c[:, us[sel] ^ (1 << i)]
    hi = PC(us) > d
    return (not np.any(c[:, hi] != 0)) and all(isinstance(x, int) for x in c.flat)


def C2(log, n, h, r, p):
    d = int(Fraction(p) * h)
    N = 1 << n
    xs = np.arange(N, dtype=np.int64)
    Phi, t = symplectic_coords(h)
    q_t = qz(t)
    Fs, Ps, zs = [], [], []
    poly, k0, k1 = window_poly(lambda k: 1 - 2 * qz((1 << k) - 1), 0, h, d)
    tail = Fraction(sum(comb(h, k) for k in range(h + 1) if not (k0 <= k <= k1)), 1 << h)
    for i in range(r):
        y = (xs >> (h * i)) & ((1 << h) - 1)
        ip = np.zeros(N, dtype=np.int64)
        for j in range(h // 2):
            ip ^= (y >> (2 * j) & 1) & (y >> (2 * j + 1) & 1)
        Fi = (1 - 2 * ip).astype(object)
        z = np.array([Phi(int(v)) ^ t for v in range(1 << h)], dtype=np.int64)[y]
        Pi = np.array([poly(kk) for kk in range(h + 1)], dtype=object)[PC(z)] * (1 - 2 * q_t)
        Fs.append(Fi)
        Ps.append(Pi)
        zs.append(z)
    rest = xs >> (h * r)
    ipR = np.zeros(N, dtype=np.int64)
    for j in range((n - h * r) // 2):
        ipR ^= (rest >> (2 * j) & 1) & (rest >> (2 * j + 1) & 1)
    R = (1 - 2 * ipR).astype(object)
    F = R.copy()
    for Fi in Fs:
        F = F * Fi
    terms = []
    for j in range(r):
        tj = R * Ps[j]
        for i in range(j):
            tj = tj * (Fs[i] - Ps[i])
        for i in range(j + 1, r):
            tj = tj * Fs[i]
        terms.append(tj)
    Err = R.copy()
    for i in range(r):
        Err = Err * (Fs[i] - Ps[i])
    assert np.all(sum(terms) + Err == F)
    intail = np.ones(N, bool)
    for z in zs:
        kz = PC(z)
        intail &= (kz < k0) | (kz > k1)
    assert not np.any((Err != 0) & ~intail)  # supported on the intersection of the tails
    true_tail = Fraction(sum(comb(h, k) for k in range(h + 1) if poly(k) != 1 - 2 * qz((1 << k) - 1)), 1 << h)
    nerr = int(np.count_nonzero(Err != 0))
    assert Fraction(nerr, N) == true_tail ** r and Fraction(int(intail.sum()), N) == tail ** r
    # degree / integrality per term in its own block coordinates (u = z_j, v = other bits)
    bit = (1 - F) // 2
    bterms = [(1 - terms[0]) // 2] + [(-tt) // 2 for tt in terms[1:]]
    assert all(np.all(2 * bterms[0] == 1 - terms[0]) for _ in [0])
    assert all(np.all(2 * bt == -tt) for bt, tt in zip(bterms[1:], terms[1:]))
    assert np.all(2 * ((-Err) // 2) == -Err)
    assert np.all(sum(bterms) + (-Err) // 2 == bit)
    for j in range(r):
        # coordinates: u = z_j (h bits), v = all other bits (x with group j zeroed)
        other = xs & ~np.int64(((1 << h) - 1) << (h * j))
        key = other * (1 << h) + zs[j]
        order = np.argsort(key)
        for arr in (terms[j], bterms[j]):
            vals = arr[order].reshape(N >> h, 1 << h)
            # rows = fibers (sorted by other), columns = u
            assert moebius_ok(vals, h, d)
    log(f"C2 PASS n={n} h={h} r={r} p={p} d={d}: window [{k0},{k1}], window tail/block={float(tail):.4f}, "
        f"true error/block={float(true_tail):.4f}; error points={nerr} = N*(true error)^r <= N*tail^r={int(intail.sum())}; "
        f"terms integral, degree <= d per fiber; bit version integral")


def C3a(log, h, p, extra=0):
    """20353119 exact agreement, one block: u = first bits of h pairs, partner bits y in v."""
    d = int(Fraction(p) * h)
    n = 2 * h + extra
    N = 1 << n
    xs = np.arange(N, dtype=np.int64)
    u = np.zeros(N, dtype=np.int64)
    y = np.zeros(N, dtype=np.int64)
    for i in range(h):
        u |= ((xs >> (2 * i)) & 1) << i
        y |= ((xs >> (2 * i + 1)) & 1) << i
    c = PC(u & y)
    F = (1 - 2 * (c & 1)).astype(object)
    G = np.empty(N, dtype=object)
    err = 0
    windows = {}
    for k in range(h + 1):
        poly, lo, hi = window_poly(lambda cc: 1 - 2 * (cc & 1), 0, k, d)
        windows[k] = (poly, lo, hi)
    ky = PC(y)
    table = {}
    for k in range(h + 1):
        poly, lo, hi = windows[k]
        table[k] = [poly(cc) for cc in range(k + 1)]
    G[:] = [table[int(kk)][int(cc)] for kk, cc in zip(ky, c)]
    E = F - G
    M = int(np.count_nonzero(E != 0))
    # exact error fraction formula: sum_k P(K=k) P(Bin(k,1/2) outside window)
    frac = sum(Fraction(comb(h, k), 1 << h) * Fraction(sum(comb(k, cc) for cc in range(k + 1)
               if not (windows[k][1] <= cc <= windows[k][2])), 1 << k) for k in range(h + 1))
    assert Fraction(M, N) <= frac
    assert Fraction(M, N) == exact_one_block_true(h, d)
    a = (h - d - 1) // 2
    V = Fraction(sum(comb(h, i) for i in range(a + 1)), 1 << h)
    assert Fraction(M, N) >= V * V
    # degree <= d in u per fiber, integer coefficients
    other = np.zeros(N, dtype=np.int64)
    pos = 0
    for i in range(h):
        other |= ((xs >> (2 * i + 1)) & 1) << pos
        pos += 1
    other |= (xs >> (2 * h)) << h
    order = np.lexsort((u, other))
    vals = G[order].reshape(N >> h, 1 << h)
    assert moebius_ok(vals, h, d)
    log(f"C3a PASS h={h} p={p} d={d} n={n}: exact agreement with M/N={M/N:.5f} (window bound {float(frac):.5f}) >= V(h,a)^2={float(V*V):.5f}; "
        f"degree <= d per fiber, integer")


def C3b(log, h, p, r, wdisc):
    d = int(Fraction(p) * h)
    n = 2 * h * r
    N = 1 << n
    xs = np.arange(N, dtype=np.int64)
    us, ys, Fs, Ps = [], [], [], []
    for b in range(r):
        u = np.zeros(N, dtype=np.int64)
        y = np.zeros(N, dtype=np.int64)
        for i in range(h):
            u |= ((xs >> (2 * h * b + 2 * i)) & 1) << i
            y |= ((xs >> (2 * h * b + 2 * i + 1)) & 1) << i
        c = PC(u & y)
        us.append(u)
        ys.append(y)
        Fs.append((1 - 2 * (c & 1)).astype(object))
        tab = {}
        for k in range(h + 1):
            poly, lo, hi = window_poly(lambda cc: 1 - 2 * (cc & 1), 0, k, d)
            tab[k] = [poly(cc) for cc in range(k + 1)]
        Ps.append(np.array([tab[int(kk)][int(cc)] for kk, cc in zip(PC(y), c)], dtype=object))
    m = np.ones(N, dtype=np.int64)
    for y in ys:
        ky = PC(y)
        m &= (np.abs(2 * ky - h) <= 2 * wdisc)
    m = m.astype(object)
    F = Fs[0]
    for Fi in Fs[1:]:
        F = F * Fi
    terms = []
    for j in range(r):
        tj = m * Ps[j]
        for i in range(j):
            tj = tj * (Fs[i] - Ps[i])
        for i in range(j + 1, r):
            tj = tj * Fs[i]
        terms.append(tj)
    E = m * F - sum(terms)
    T = sum(terms) + E
    intail = m.astype(bool)
    for u, y in zip(us, ys):
        kk, cc = PC(y), PC(u & y)
        lo = np.array([window_bounds(int(k), d)[0] for k in range(h + 1)])[kk]
        hi = np.array([window_bounds(int(k), d)[1] for k in range(h + 1)])[kk]
        intail &= (cc < lo) | (cc > hi)
    assert not np.any((E != 0) & ~intail)
    assert np.all(T == m * F) and max(abs(int(v)) for v in T) == 1
    mse = Fraction(int(np.count_nonzero(m == 0)), N)
    Mpts = int(np.count_nonzero(E != 0))
    for j in range(r):
        other = xs.copy()
        for i in range(h):
            other &= ~np.int64(1 << (2 * h * j + 2 * i))
        order = np.lexsort((us[j], other))
        assert moebius_ok(terms[j][order].reshape(N >> h, 1 << h), h, d)
    log(f"C3b PASS h={h} r={r} p={p} d={d} n={n} discard |2|y|-h|>{2*wdisc}: T=m*F, ||T||_inf=1, "
        f"MSE={float(mse):.4f}, corrections M/N={Mpts/N:.5f}; terms degree <= d per fiber, integer")


def C4(log):
    for h in range(1, 41):
        # S_K: sum over h positions of y_i*sigma_i, y ~ Bernoulli(1/2), sigma ~ +-1
        dist = {0: Fraction(1)}
        for _ in range(h):
            nd = {}
            for s, pr in dist.items():
                for ds, q in ((0, Fraction(1, 2)), (1, Fraction(1, 4)), (-1, Fraction(1, 4))):
                    nd[s + ds] = nd.get(s + ds, 0) + pr * q
            dist = nd
        for s2 in range(-2 * h, 2 * h + 1, 2):
            want = Fraction(comb(2 * h, (s2 + 2 * h) // 2), 1 << (2 * h))
            assert dist.get(s2 // 2, 0) == want
    log("C4 PASS: S_K has the law of S_(2h)/2 exactly for h = 1..40")


def two_ball_exact(h, k, a):
    D = h - k
    cum, acc = [], 0
    for m in range(k + 1):
        acc += comb(k, m)
        cum.append(acc)
    tot = 0
    for i in range(D + 1):
        mmax = a - max(i, D - i)
        if mmax < 0:
            continue
        tot += comb(D, i) * cum[min(mmax, k)]
    return Fraction(tot, 1 << h)


def single_term(h, k, a):
    D = h - k
    m = a - (D + 1) // 2
    if m < 0 or m > k:
        return Fraction(0)
    return Fraction(comb(D, D // 2) * comb(k, m), 1 << h)


def lg(fr):
    if fr == 0:
        return float("-inf")  # count empty: h too small for the h^(2/3) deviation
    return math.log2(fr.numerator) - math.log2(fr.denominator)


def C5(log):
    # (i) single-term <= exact for all k, h <= 120; exponents at k = h/2 (+- h^(2/3))
    for h in range(4, 121, 4):
        for p in (Fraction(1, 8), Fraction(1, 4), Fraction(3, 8)):
            d = int(p * h)
            a = (h - d - 1) // 2
            for k in range(h + 1):
                assert single_term(h, k, a) <= two_ball_exact(h, k, a)
    log("C5(i) PASS: 20353119 single-term count <= exact two-ball probability for all k, h <= 120, p in {1/8,1/4,3/8}")
    for p in (0.1, 0.25, 0.4):
        pf = Fraction(p).limit_denominator(100)
        Cp = g(p) / 2
        parts = []
        for h in (1000, 10000, 100000):
            d = int(pf * h)
            a = (h - d - 1) // 2
            vals = []
            for k in (h // 2, h // 2 - round(h ** (2 / 3)), h // 2 + round(h ** (2 / 3))):
                vals.append(-lg(single_term(h, k, a)) / h)
            ex = (-lg(two_ball_exact(h, h // 2, a)) / h) if h <= 1000 else float("nan")
            parts.append(f"h={h}: single {vals[0]:.5f} (k=h/2+-h^(2/3): {vals[1]:.4f},{vals[2]:.4f}) exact {ex:.5f}")
        log(f"C5(i) p={p}: C(p)={Cp:.5f}; " + "; ".join(parts))
    # (ii) thresholds
    log("C5(ii) p: g(p)=1-H(1/2-p) | g(p/2) | C(p)=g(p)/2 | 2g(p/2) || r-thresholds: LB 1/g(p), constr53044 1/g(p/2), bounded 1/C(p)")
    for p in (0.02, 0.05, 0.1, 0.2, 0.3, 0.4, 0.45):
        log(f"   p={p}: {g(p):.5f} | {g(p/2):.5f} | {g(p)/2:.5f} | {2*g(p/2):.5f} || "
            f"{1/g(p):.2f} | {1/g(p/2):.2f} | {2/g(p):.2f}   (x p^2: {p*p/g(p):.4f}, {p*p/g(p/2):.4f}, {2*p*p/g(p):.4f})")
    log(f"   limits x p^2: ln2/2={math.log(2)/2:.4f}, 2ln2={2*math.log(2):.4f}, ln2={math.log(2):.4f}")
    # (iii) inequalities on a grid
    for i in range(1, 5000):
        p = i / 10000
        assert g(p / 2) <= g(p) / 4 + 1e-15 and 2 * g(p / 2) <= g(p) / 2 + 1e-15
    log("C5(iii) PASS: g(p/2) <= g(p)/4 on a grid of 4999 p in (0,1/2) (series: g(x)=sum_k (2x)^(2k)/(2k(2k-1)ln2), all k>=1 terms shrink by >= 4)")
    # (iv) finite-h consistency, exact
    cnt = 0
    for h in (16, 32, 64, 128, 256):
        for p in (Fraction(1, 8), Fraction(1, 4), Fraction(3, 8)):
            d = int(p * h)
            # 20353044 central window on Bin(h,1/2)
            tail = sym_true_tail(h, d)
            V = lambda t: Fraction(sum(comb(h, i) for i in range(max(-1, min(t, h)) + 1)), 1 << h)
            for r in (1, 2, 3, 4):
                lb = max(V(a) ** r * (1 - r * V(a + d)) for a in range(h + 1))
                assert tail ** r >= lb
                cnt += 1
            # 20353119 exact one block vs V(h,a)^2 and vs the unbounded LB
            a2 = (h - d - 1) // 2
            ex = exact_one_block_true(h, d)
            assert ex >= V(a2) ** 2
            assert ex >= max(V(a) * (1 - V(a + d)) for a in range(h + 1))
            cnt += 2
            if h == 256:
                log(f"C5(iv) h=256 p={p}: -log2(tail)/h={-lg(tail)/h:.4f} (g(p/2)={g(float(p)/2):.4f}); "
                    f"-log2(exact-1-block)/h={-lg(ex)/h:.4f} (2g(p/2)={2*g(float(p)/2):.4f}); "
                    f"-log2(V(h,a)^2)/h={-2*lg(V(a2))/h:.4f}")
    log(f"C5(iv) PASS: {cnt} exact finite-h comparisons, true error counts of the constructions >= the lower bounds")


def exact_one_block_true(h, d):
    tot = 0
    for k in range(h + 1):
        poly, lo, hi = window_poly(lambda cc: 1 - 2 * (cc & 1), 0, k, d)
        tot += comb(h, k) * (1 << (h - k)) * sum(comb(k, c) for c in range(k + 1) if poly(c) != 1 - 2 * (c & 1))
    return Fraction(tot, 1 << (2 * h))


def sym_true_tail(h, d):
    poly, k0, k1 = window_poly(lambda k: 1 - 2 * qz((1 << k) - 1), 0, h, d)
    return Fraction(sum(comb(h, k) for k in range(h + 1) if poly(k) != 1 - 2 * qz((1 << k) - 1)), 1 << h)


def window_bounds(k, d):
    if d >= k:
        return 0, k
    lo = (k - d) // 2
    return lo, lo + d


def main():
    log = lambda s: print(s, flush=True)
    C1(log)
    C4(log)
    C5(log)
    C2(log, 12, 4, 3, "1/4")
    C2(log, 14, 6, 2, "1/3")
    C2(log, 14, 4, 3, "1/4")
    C3a(log, 6, "1/3")
    C3a(log, 7, "2/7", extra=1)
    C3b(log, 4, "1/4", 2, 1)
    C3b(log, 4, "3/8", 2, 0)
    log("ALL PASS")


if __name__ == "__main__":
    main()
