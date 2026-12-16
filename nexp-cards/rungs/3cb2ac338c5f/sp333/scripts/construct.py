"""Divisor (partial-fraction) construction for card 3cb2ac338c5f, and its exact check.

K = F2[x]/(f), f irreducible of degree n = 2m, alpha = class of x.  Places of F2(x):
finite ones = monic irreducible q (degree deg q), plus infinity (degree 1).
An effective divisor E = sum a_Q Q of degree n gives the basis
    block(Q finite) = { alpha^r / q(alpha)^s : 0 <= r < deg q, 1 <= s <= a_Q }
    block(inf)      = { alpha^r : 0 <= r < a_inf }
and for every sub-divisor E' = sum b_Q Q (0 <= b_Q <= a_Q) of degree m the set
J(E') = { (Q, r, s) : s <= b_Q } (resp. r < b_inf) has
    span(e_J(E')) = q_{E'}(alpha)^{-1} * span(1, alpha, ..., alpha^(m-1)),
    q_{E'} = prod over finite Q of q^{b_Q}   (partial fractions).
So all these coordinate subspaces lie in one K*-orbit and
    P(B, J(E'_0)) >= D(E) := #{E' <= E : deg E' = m}.

usage: python3 -I construct.py verify      exact P for explicit E, n = 4..16
       python3 -I construct.py optimize N  max of D(E) over all E, n <= N
       python3 -I construct.py asym N      the family 2t distinct degree-k places
"""
import sys
import os
import itertools
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import IRRED, mul, inv, power, patterns, independent, is_irreducible


def irreducibles(d):
    if d == 1:
        return [0b10, 0b11]
    return [p for p in range(1 << d, 1 << (d + 1)) if p & 1 and is_irreducible(p, d)]


def mobius(k):
    r, p = 1, 2
    while p * p <= k:
        if k % p == 0:
            k //= p
            if k % p == 0:
                return 0
            r = -r
        p += 1
    return -r if k > 1 else r


def nplaces(d):
    """number of places of F2(x) of degree d (infinity counted in degree 1);
    Gauss: number of monic irreducibles = (1/d) sum_{e | d} mu(e) 2^(d/e)."""
    if d == 1:
        return 3
    return sum(mobius(e) * 2 ** (d // e) for e in range(1, d + 1) if d % e == 0) // d


def build(n, E):
    """E: list of (q, a) with q an int polynomial or 'inf'.  Returns basis list and
    block index map {(q, level): [indices]} ."""
    poly = IRRED[n]
    B = []
    blocks = []
    for q, a in E:
        if q == "inf":
            idx = []
            for r in range(a):
                idx.append(len(B))
                B.append(power(2, r, n, poly))
            # level s (1..a) of the inf chain = element alpha^(s-1)
            blocks.append((q, 1, a, [[i] for i in idx]))
        else:
            d = q.bit_length() - 1
            qa = q if d < n else None  # q(alpha) = q reduced mod f; d < n always here
            qinv = inv(qa, n, poly)
            levels = []
            for s in range(1, a + 1):
                lv = []
                qs = power(qinv, s, n, poly)
                for r in range(d):
                    lv.append(len(B))
                    B.append(mul(power(2, r, n, poly), qs, n, poly))
                levels.append(lv)
            blocks.append((q, d, a, levels))
    assert len(B) == n, (len(B), n)
    assert independent(B), "basis dependent"
    return B, blocks


def subdivisors(blocks, m):
    """all (b_Q) with sum b_Q deg Q = m; yields index masks."""
    ranges = [range(a + 1) for (_, _, a, _) in blocks]
    for bs in itertools.product(*ranges):
        if sum(b * d for b, (_, d, _, _) in zip(bs, blocks)) != m:
            continue
        mask = 0
        for b, (_, _, _, levels) in zip(bs, blocks):
            for lv in levels[:b]:
                for i in lv:
                    mask |= 1 << i
        yield bs, mask


def D_count(degs_mults, m):
    """coefficient of z^m in prod (1 + z^d + ... + z^{a d})."""
    c = [1] + [0] * m
    for d, a in degs_mults:
        new = [0] * (m + 1)
        for i, v in enumerate(c):
            if v:
                for b in range(a + 1):
                    if i + b * d <= m:
                        new[i + b * d] += v
        c = new
    return c[m]


def verify():
    cases = {
        4: [("inf", 2), (0b10, 1), (0b11, 1)],
        6: [("inf", 2), (0b10, 2), (0b11, 2)],
        8: [("inf", 2), (0b10, 2), (0b11, 2), (0b111, 1)],
        10: [("inf", 3), (0b10, 3), (0b11, 2), (0b111, 1)],
        12: [("inf", 4), (0b10, 3), (0b11, 3), (0b111, 1)],
        14: [("inf", 4), (0b10, 4), (0b11, 4), (0b111, 1)],
        16: [("inf", 4), (0b10, 4), (0b11, 3), (0b111, 1), (0b1011, 1)],
    }
    for n, E in cases.items():
        m = n // 2
        poly = IRRED[n]
        B, blocks = build(n, E)
        subs = list(subdivisors(blocks, m))
        pred = set(mask for _, mask in subs)
        I = subs[0][1]
        got = patterns(B, I, n, poly)
        ok = pred <= got
        dm = [(d, a) for (_, d, a, _) in blocks]
        print(f"n={n} E={[(q if q == 'inf' else bin(q)[2:], a) for q, a in E]}: D(E)={len(pred)} "
              f"(formula {D_count(dm, m)}), exact P(B,I)={len(got)}, predicted subset of patterns: {ok}",
              flush=True)
        assert ok and len(pred) == D_count(dm, m)
        print("   B =", B)


def optimize(N):
    """max D(E) over effective E of degree n (multiplicities sorted within a degree)."""
    npl = {d: nplaces(d) for d in range(1, N + 1)}
    for n in range(2, N + 1, 2):
        m = n // 2
        best = [0, None]

        def rec(d, rem, cur):
            if rem == 0:
                v = D_count(cur, m)
                if v > best[0]:
                    best[0] = v
                    best[1] = list(cur)
                return
            if d > rem:
                return
            # choose a non-increasing tuple of multiplicities for the places of degree d
            def tup(k, maxa, rem2, acc):
                rec(d + 1, rem2, cur + acc)
                if k == npl[d]:
                    return
                for a in range(min(maxa, rem2 // d), 0, -1):
                    tup(k + 1, a, rem2 - a * d, acc + [(d, a)])
            tup(0, rem // d, rem, [])
        rec(1, n, [])
        print(f"n={n}: max D(E) = {best[0]}  E (degree, multiplicity) = {best[1]}  C(n,n/2) = {comb(n, m)}",
              flush=True)


def asym(N):
    """family: 2t distinct places of degree k, plus 2r copies of infinity: n = 2tk + 2r."""
    from math import log2
    npl = {}
    for n in range(4, N + 1, 2):
        best = (0, None)
        for k in range(1, 14):
            if k not in npl:
                npl[k] = nplaces(k)
            t = min(npl[k] // 2, n // (2 * k))
            if t == 0:
                continue
            v = comb(2 * t, t)
            if v > best[0]:
                best = (v, (k, t))
        print(f"n={n}: C(2t,t) = {best[0]} with (k,t) = {best[1]};  2^(n/(log2 n + 2))/(4(n+1)) = "
              f"{2 ** (n / (log2(n) + 2)) / (4 * (n + 1)):.3g}; n^3 = {n ** 3}")


if __name__ == "__main__":
    if sys.argv[1] == "verify":
        verify()
    elif sys.argv[1] == "optimize":
        optimize(int(sys.argv[2]))
    elif sys.argv[1] == "asym":
        asym(int(sys.argv[2]))
