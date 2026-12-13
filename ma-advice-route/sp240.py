#!/usr/bin/env python3
"""sp240.py: side project 240, exact checks of pjscruggs 20352747 (integer probabilistic polynomials by flipping
whole summands).  Self-contained; run as  python3 -I sp240.py [E1 E2 ...]  (default: all).

 E1  Integer step: the Vandermonde coefficient of C(T, k) is divisible by 2^k (asserted), equals the closed form
     c_k = (-1)^(a+k) sum_{i <= w-k} 2^i C(a+i-1, i), c_0 is odd, the window polynomial is (-1)^T on [a, a+w] and odd at
     every integer T; coefficient sizes for the post's windows.
 E2  d = 1 (n = 10, 12, 14): generic builder below; closed-form expansion == brute-force expansion over k-subsets and
     the 2 or 3 terms per factor; per-node checks (N1-N5); top checks (multilinear degree, bit version).  For one P and
     ALL 2^m masks: at every x the failing masks are a subset of {T outside the window}; their count vs the tail.
 E3  d = 2 (n = 10, 12) and d = 3 (n = 10): full recursion with per-node checks.
 E4  Failure statistics at n = 10, d = 2, against the per-node union bound; independent vs shared child masks.
 E5  Parity (d = 1) lower bound by the Smolensky-type count vs the best window, exact integers.
 E6  Degree arithmetic for L = ceil(log2 n)^2 (post's parameters) and eps_{d,p} for the degree-pn version.

Per-node checks of the builder (node = one sign (-1)^G, G a GF(2) polynomial):
 N1 expansion with the EXACT child signs equals (-1)^G wherever T is in the window (the integer step);
 N2 lemma: Q = (-1)^G wherever T is in the window and every child with nonzero coefficient function is correct;
 N3 Q is odd at every x;  N4 #terms (M, S) <= R = sum_{k<=w} C(m,k) 3^k, #distinct children <= sum_{s<=w} C(m,s);
 N5 tracked degree <= w + max child degree.
"""
import sys, time, random, itertools
from math import comb, ceil, floor, sqrt, log2, log, lgamma, inf, isqrt
import numpy as np

T0 = time.time()
FAILS = []


def say(*a):
    print(*a, flush=True)


def check(name, cond):
    cond = bool(cond)
    if not cond:
        FAILS.append(name)
        say("   ** FAIL:", name)
    return cond


# ---------------------------------------------------------------- window polynomial, integer coefficients
def gbinom(x, k):
    """generalized binomial C(x, k) for any integer x, exact"""
    c = 1
    for i in range(k):
        num = c * (x - i)
        assert num % (i + 1) == 0
        c = num // (i + 1)
    return c


def coeffs_vdm(a, w):
    """c_k with (-1)^a sum_{j<=w} (-2)^j C(T-a, j) = sum_k 2^k c_k C(T, k), via C(T-a, j) = sum_k C(T,k) C(-a, j-k)."""
    out = []
    for k in range(w + 1):
        full = (-1) ** a * sum((-2) ** j * gbinom(-a, j - k) for j in range(k, w + 1))
        if full % (1 << k):
            raise AssertionError(f"coefficient of C(T,{k}) not divisible by 2^{k} (a={a}, w={w})")
        out.append(full // (1 << k))
    return out


def coeffs_fast(a, w):
    """closed form c_k = (-1)^(a+k) sum_{i <= w-k} 2^i C(a+i-1, i)"""
    s, acc, t = [], 0, 1
    for i in range(w + 1):
        if i > 0:
            t = t * (a + i - 1) // i
        acc += (1 << i) * t
        s.append(acc)
    return [(-1) ** (a + k) * s[w - k] for k in range(w + 1)]


def pval(cs, T):
    return sum(c * (1 << k) * gbinom(T, k) for k, c in enumerate(cs))


def window(m, t):
    if t == inf:
        return 0, m
    a = max(0, ceil(m / 2 - t))
    hi = min(m, floor(m / 2 + t))
    return a, hi


def tail(m, a, hi):
    return 1 - sum(comb(m, j) for j in range(a, hi + 1)) / 2 ** m


def E1():
    say("E1  integer step")
    ok_fast = ok_odd0 = ok_win = ok_oddall = True
    coinc = outside = 0
    for a in range(0, 41):
        for w in range(0, 25):
            cs = coeffs_vdm(a, w)  # raises unless 2^k | coefficient of C(T, k)
            ok_fast &= cs == coeffs_fast(a, w)
            ok_odd0 &= cs[0] % 2 == 1
            for T in range(a, a + w + 1):
                ok_win &= pval(cs, T) == (-1) ** T
            for T in list(range(-6, 0)) + list(range(0, a)) + list(range(a + w + 1, a + w + 41)):
                v = pval(cs, T)
                ok_oddall &= v % 2 == 1
                if T >= 0:
                    outside += 1
                    coinc += v == (-1) ** T
    vdm = all(gbinom(T - a, j) == sum(gbinom(T, k) * gbinom(-a, j - k) for k in range(j + 1))
              for a in range(0, 21) for j in range(0, 13) for T in range(-10, 61))
    say(f"  a = 0..40, w = 0..24 (1025 windows): 2^k | coefficient of C(T,k) for all k (asserted); closed form agrees: {ok_fast};"
        f" c_0 odd: {ok_odd0}; equals (-1)^T on [a, a+w]: {ok_win}; odd at every tested integer T (window, below, above,"
        f" negative): {ok_oddall}; Vandermonde identity (a <= 20, j <= 12, T = -10..60): {vdm}")
    say(f"  outside the window the value equals (-1)^T at {coinc} of {outside} tested T >= 0 (so failure set is a subset of"
        f" 'T outside', not always equal)")
    for nm, c in (("E1 closed form", ok_fast), ("E1 c0 odd", ok_odd0), ("E1 window exact", ok_win),
                  ("E1 odd everywhere", ok_oddall), ("E1 Vandermonde", vdm)):
        check(nm, c)
    say("  coefficient sizes for the post's window (half-width sqrt(n(L+2)), L = ceil(log2 n)^2):")
    for n in (64, 256, 1024, 4096, 16384):
        L = ceil(log2(n)) ** 2
        a, hi = window(n, sqrt(n * (L + 2)))
        w = hi - a
        cs = coeffs_fast(a, w)
        b = max(abs(c).bit_length() for c in cs)
        say(f"    n = {n}: L = {L}, window [{a}, {hi}], w = {w}; max |c_k| has {b} bits = {b / n:.3f} n")


# ---------------------------------------------------------------- the cube
class Cube:
    def __init__(s, n):
        s.n, s.N = n, 1 << n
        s.xs = np.arange(s.N, dtype=np.int64)
        s.bit = [(s.xs >> i) & 1 for i in range(n)]
        s.pc = np.array([bin(v).count("1") for v in range(s.N)], dtype=np.int64)
        s.mc = {}

    def mono(s, m):
        t = s.mc.get(m)
        if t is None:
            t = ((s.xs & m) == m).astype(np.int64)
            s.mc[m] = t
        return t

    def poly(s, G):
        acc = np.zeros(s.N, dtype=np.int64)
        for m in G:
            acc ^= s.mono(m)
        return acc

    def zeta(s, c):  # values A(x) = sum_{M subset of x} c[M]
        c = c.copy()
        for i in range(s.n):
            v = c.reshape(-1, 2, 1 << i)
            v[:, 1, :] += v[:, 0, :]
        return c

    def mobius(s, f):  # multilinear coefficients from values
        c = np.array(f, dtype=object).copy()
        for i in range(s.n):
            v = c.reshape(-1, 2, 1 << i)
            v[:, 1, :] -= v[:, 0, :]
        return c


def decompose(G):
    """P = c + sum_i x_i B_i: each nonconstant monomial goes to its lowest variable."""
    c = 1 if 0 in G else 0
    B = {}
    for m in G:
        if m:
            i = (m & -m).bit_length() - 1
            B.setdefault(i, set()).add(m ^ (1 << i))
    return c, {i: frozenset(v) for i, v in B.items()}


def expand_brute(I, r, cs, w):
    """sum_k c_k sum_{|K|=k} prod_{i in K} (2u_i), 2u_i = x_i - x_i s_i (r_i = 0) or 2 - x_i + x_i s_i (r_i = 1),
    expanded literally; returns {(M, S): coefficient} for the terms c * x^M * prod_{i in S} s_i"""
    terms = {}
    for k in range(0, min(w, len(I)) + 1):
        for K in itertools.combinations(I, k):
            opts = [((1, 1 << i, 0), (-1, 1 << i, 1 << i)) if r[i] == 0 else
                    ((2, 0, 0), (-1, 1 << i, 0), (1, 1 << i, 1 << i)) for i in K]
            for ch in itertools.product(*opts):
                cf, M, S = cs[k], 0, 0
                for (cc, mx, sx) in ch:
                    cf *= cc
                    M |= mx
                    S |= sx
                terms[(M, S)] = terms.get((M, S), 0) + cf
    return {key: v for key, v in terms.items() if v != 0}


def expand_closed(I, r, cs, w):
    """same, closed form: K = M + J with J inside {r_i = 1} minus M; coefficient
    (-1)^(|M n R| + |S|) * sum_j c_{|M|+j} 2^j C(|R \\ M|, j)"""
    Rmask = sum(1 << i for i in I if r[i])
    nR = bin(Rmask).count("1")
    gmemo = {}
    terms = {}
    for mm in range(0, min(w, len(I)) + 1):
        for M in itertools.combinations(I, mm):
            Mm = sum(1 << i for i in M)
            inR = bin(Mm & Rmask).count("1")
            q = nR - inR
            g = gmemo.get((mm, q))
            if g is None:
                g = sum(cs[mm + j] * (1 << j) * comb(q, j) for j in range(0, w - mm + 1))
                gmemo[(mm, q)] = g
            if g == 0:
                continue
            base = -g if inR % 2 else g
            S = Mm
            while True:
                terms[(Mm, S)] = -base if bin(S).count("1") % 2 else base
                if S == 0:
                    break
                S = (S - 1) & Mm
    return terms


class Node:
    __slots__ = ("Q", "sg", "deg", "pb")

    def __init__(s, Q, sg, deg, pb):
        s.Q, s.sg, s.deg, s.pb = Q, sg, deg, pb


class Ctx:
    def __init__(s, cube, halfw, rng, shared=False, fastlin_from=99, brute_budget=0, brute_cost=300000):
        s.cube, s.halfw, s.rng = cube, halfw, rng
        s.shared, s.fastlin_from = shared, fastlin_from
        s.brute_budget, s.brute_cost = brute_budget, brute_cost
        s.levelmask = {}
        s.st = {}
        s.forced_r = None

    def rbits(s, level, I):
        if level == 1 and s.forced_r is not None:
            return {i: (s.forced_r >> j) & 1 for j, i in enumerate(I)}
        if s.shared:
            if level not in s.levelmask:
                s.levelmask[level] = s.rng.getrandbits(s.cube.n)
            return {i: (s.levelmask[level] >> i) & 1 for i in I}
        return {i: s.rng.getrandbits(1) for i in I}


def build(ctx, G, level):
    cu = ctx.cube
    sg = 1 - 2 * cu.poly(G)
    st = ctx.st.setdefault(level, dict(nodes=0, maxterms=0, maxch=0, maxw=0, maxm=0, brute=0, fast=0))
    st["nodes"] += 1
    c, B = decompose(G)
    if not B:
        return Node(np.array(sg, dtype=object), sg, 0, 0.0)
    I = sorted(B)
    m = len(I)
    r = ctx.rbits(level, I)
    T = np.zeros(cu.N, dtype=np.int64)
    for i in I:
        T += (cu.bit[i] & cu.poly(B[i])) ^ r[i]
    a, hi = window(m, ctx.halfw(level, m))
    w = hi - a
    cs = coeffs_fast(a, w)
    s0 = -1 if (c + sum(r.values())) % 2 else 1
    inwin = (T >= a) & (T <= hi)
    st["maxw"] = max(st["maxw"], w)
    st["maxm"] = max(st["maxm"], m)
    linear = all(Bi <= frozenset([0]) for Bi in B.values())
    if linear and level >= ctx.fastlin_from:
        # children are constants; the expansion collapses to s0 * p(T) (identity checked on the generic path)
        st["fast"] += 1
        Q = np.array([s0 * pval(cs, t) for t in range(m + 1)], dtype=object)[T]
        check(f"N1/N2 fast L{level}", np.all(Q[inwin] == sg[inwin]))
        check(f"N3 fast L{level}", np.all(Q % 2 == 1))
        return Node(Q, sg, w, tail(m, a, hi))
    terms = expand_closed(I, r, cs, w)
    cost = sum(comb(m, k) * 3 ** k for k in range(min(w, m) + 1))
    if ctx.brute_budget > 0 and cost <= ctx.brute_cost:
        ctx.brute_budget -= 1
        st["brute"] += 1
        check(f"brute == closed expansion L{level}", expand_brute(I, r, cs, w) == terms)
    skeys = {}

    def skey(S):
        k = skeys.get(S)
        if k is None:
            acc = set()
            for i in I:
                if (S >> i) & 1:
                    acc ^= B[i]
            k = skeys[S] = frozenset(acc)
        return k

    groups = {}
    for (M, S), cf in terms.items():
        key = skey(S)
        g = groups.get(key)
        if g is None:
            g = groups[key] = [np.zeros(cu.N, dtype=object), 0]
        g[0][M] += cf
        g[1] = max(g[1], bin(M).count("1"))
    Rb = sum(comb(m, k) * 3 ** k for k in range(w + 1))
    Cb = sum(comb(m, s) for s in range(w + 1))
    check(f"N4 L{level}", len(terms) <= Rb and len(groups) <= Cb)
    st["maxterms"] = max(st["maxterms"], len(terms))
    st["maxch"] = max(st["maxch"], len(groups))
    Q = np.zeros(cu.N, dtype=object)
    Qex = np.zeros(cu.N, dtype=object)
    bad = np.zeros(cu.N, dtype=bool)
    deg, cdeg, pb = 0, 0, tail(m, a, hi)
    for key, (coef, mM) in groups.items():
        A = cu.zeta(coef)
        ch = build(ctx, key, level + 1)
        Q += A * ch.Q
        Qex += A * ch.sg
        bad |= (A != 0) & (ch.Q != ch.sg)
        deg = max(deg, mM + ch.deg)
        cdeg = max(cdeg, ch.deg)
        pb += ch.pb
    Q *= s0
    Qex *= s0
    check(f"N1 L{level}", np.all(Qex[inwin] == sg[inwin]))
    good = inwin & ~bad
    check(f"N2 L{level}", np.all(Q[good] == sg[good]))
    check(f"N3 L{level}", np.all(Q % 2 == 1))
    check(f"N5 L{level}", deg <= w + cdeg)
    return Node(Q, sg, deg, pb)


def rand_poly(n, d, rng, dens=0.5):
    """random GF(2) polynomial with all degree-d monomials w.p. dens and lower monomials w.p. 1/2"""
    G = set()
    for dd in range(d + 1):
        for cmb in itertools.combinations(range(n), dd):
            if rng.random() < (dens if dd == d else 0.5):
                G.add(sum(1 << i for i in cmb))
    return frozenset(G)


def top_checks(cu, G, node, label):
    F = cu.mobius(node.Q)
    nz = np.array([v != 0 for v in F])
    degQ = int(cu.pc[nz].max()) if nz.any() else 0
    P = cu.poly(G)
    ok = node.Q == node.sg
    half = (1 - node.Q) // 2
    Fh = cu.mobius(half)
    nzh = np.array([v != 0 for v in Fh])
    degH = int(cu.pc[nzh].max()) if nzh.any() else 0
    bits = max(abs(int(v)).bit_length() for v in F)
    check(f"{label} degree", degQ <= node.deg)
    check(f"{label} bit version", np.all(half[ok] == P[ok]) and degH <= node.deg)
    return degQ, degH, bits, float(1 - ok.mean())


def run_construction(n, d, halfws, seed, nsamp, shared=False, fastlin_from=99, brute_budget=0, dens=0.5, label="",
                     brute_cost=300000):
    rng = random.Random(seed)
    cu = Cube(n)
    G = rand_poly(n, d, rng, dens)
    hw = (lambda level, m: halfws[min(level, len(halfws)) - 1])
    for sidx in range(nsamp):
        ctx = Ctx(cu, hw, rng, shared=shared, fastlin_from=fastlin_from, brute_budget=brute_budget, brute_cost=brute_cost)
        t = time.time()
        node = build(ctx, G, 1)
        degQ, degH, bits, frac = top_checks(cu, G, node, f"{label} top")
        lv = "; ".join(f"L{k}: {v['nodes']} nodes, m<={v['maxm']}, w<={v['maxw']}, terms<={v['maxterms']}, children<={v['maxch']}"
                       + (f", brute-checked {v['brute']}" if v['brute'] else "") + (f", fast {v['fast']}" if v['fast'] else "")
                       for k, v in sorted(ctx.st.items()))
        say(f"  {label} n={n} d={d} |G|={len(G)} half-widths {halfws}{' shared masks' if shared else ''} sample {sidx}:"
            f" multilinear deg {degQ} (bit version {degH}) <= tracked {node.deg}; max coeff {bits} bits;"
            f" wrong at {frac:.3f} of x; union bound {node.pb:.3g}; {time.time() - t:.1f}s")
        say(f"      {lv}")


def E2():
    say("E2  d = 1")
    cu = Cube(6)  # zeta/mobius sanity
    f = np.array([random.Random(1).randint(-9, 9) for _ in range(64)], dtype=object)
    check("zeta(mobius) = id", np.all(cu.zeta(cu.mobius(f)) == f))
    run_construction(10, 1, [2.0], 11, 3, brute_budget=9, dens=0.9, label="E2")
    run_construction(12, 1, [2.5], 12, 2, brute_budget=9, dens=0.9, label="E2")
    run_construction(14, 1, [3.5], 13, 2, brute_budget=2, brute_cost=4 * 10 ** 6, dens=1.0, label="E2")
    # exhaustive over all masks for one P
    for (n, t) in ((10, 2.0), (10, 3.0), (11, 2.5)):
        rng = random.Random(100 + n)
        cu = Cube(n)
        G = rand_poly(n, 1, rng, dens=1.0)
        c, B = decompose(G)
        m = len(B)
        a, hi = window(m, t)
        hw = lambda level, mm: t
        fails = np.zeros(cu.N, dtype=np.int64)
        outs = np.zeros(cu.N, dtype=np.int64)
        sub = True
        I = sorted(B)
        for rm in range(1 << m):
            ctx = Ctx(cu, hw, rng)
            ctx.forced_r = rm
            node = build(ctx, G, 1)
            T = np.zeros(cu.N, dtype=np.int64)
            for j, i in enumerate(I):
                T += (cu.bit[i] & cu.poly(B[i])) ^ ((rm >> j) & 1)
            out = (T < a) | (T > hi)
            wrong = node.Q != node.sg
            sub &= bool(np.all(~wrong | out))
            fails += wrong
            outs += out
        exp_out = 2 ** m - sum(comb(m, j) for j in range(a, hi + 1))
        check("E2 exhaustive failure subset", sub)
        check("E2 exhaustive outside count", np.all(outs == exp_out))
        say(f"  E2 exhaustive: n={n}, m={m} active variables, window [{a},{hi}], all {1 << m} masks: failing masks subset of"
            f" 'T outside' at every x: {sub}; 'T outside' count = {exp_out} = 2^m * tail at every x:"
            f" {bool(np.all(outs == exp_out))}; failing-mask count per x in [{fails.min()}, {fails.max()}]")


def E3():
    say("E3  d = 2, 3: full recursion")
    run_construction(10, 2, [2.0, 2.0], 21, 3, brute_budget=6, label="E3")
    run_construction(10, 2, [2.5, 1.5], 22, 2, brute_budget=6, label="E3")
    run_construction(10, 2, [2.0, 2.0], 23, 2, shared=True, brute_budget=4, label="E3")
    run_construction(12, 2, [2.0, 2.0], 24, 2, brute_budget=6, label="E3")
    run_construction(10, 3, [2.0, 1.5, 1.5], 31, 2, brute_budget=6, fastlin_from=3, dens=0.3, label="E3")
    run_construction(9, 3, [1.5, 1.5, 1.5], 32, 2, brute_budget=6, dens=0.5, label="E3")


def E4():
    say("E4  failure statistics, d = 2, n = 10: one fixed P, many samples (linear nodes via the checked fast path)")
    n, d = 10, 2
    rng0 = random.Random(41)
    cu = Cube(n)
    G = rand_poly(n, d, rng0)
    for (halfws, shared, ns) in (([2.0, inf], False, 400), ([inf, 2.0], False, 150), ([inf, 2.0], True, 150),
                                 ([2.5, 2.5], False, 300), ([2.5, 2.5], True, 300)):
        rng = random.Random(4242)
        hw = (lambda level, m, h=halfws: h[min(level, len(h)) - 1])
        wrong = np.zeros(cu.N, dtype=np.int64)
        pbs = []
        for s in range(ns):
            ctx = Ctx(cu, hw, rng, shared=shared, fastlin_from=2)
            node = build(ctx, G, 1)
            wrong += node.Q != node.sg
            pbs.append(node.pb)
        fr = wrong / ns
        c, B = decompose(G)
        a, hi = window(len(B), halfws[0])
        say(f"  half-widths {halfws}{' shared child masks' if shared else ' independent child masks'}, {ns} samples:"
            f" empirical failure prob max_x {fr.max():.3f}, mean_x {fr.mean():.3f}; level-1 tail {tail(len(B), a, hi):.3f};"
            f" union bound (mean over samples) {np.mean(pbs):.3g}")
        if halfws[1] == inf:
            sd = sqrt(tail(len(B), a, hi) * (1 - tail(len(B), a, hi)) / ns)
            check("E4 children exact: failure <= tail", fr.max() <= tail(len(B), a, hi) + 5 * sd)


def E5():
    say("E5  parity (d = 1): Smolensky-type lower bound vs the best window (exact integers)")
    say("     D_low(L) = least D with sum_{j <= (n+D)/2} C(n,j) >= (1 - 2^-L) 2^n  (any real polynomial agreeing with parity"
        " on a 1 - 2^-L fraction);  w_opt(L) = least width of a window with Bin(n,1/2) mass >= 1 - 2^-L;"
        "  w_post = window of half-width sqrt(n(L+2))")
    for n in (64, 256, 1024, 4096):
        pre, acc = [], 0
        for j in range(n + 1):
            acc += comb(n, j)
            pre.append(acc)
        full = 1 << n
        mass = lambda lo, hi: pre[hi] - (pre[lo - 1] if lo > 0 else 0)
        Ls = sorted({4, 8, 16, ceil(log2(n)) ** 2, n // 8, n // 4})

        def dlow(L):
            return next(D for D in range(n + 1) if (pre[min(n, (n + D) // 2)] << L) >= ((1 << L) - 1) * full)

        def wopt(L):
            for w in range(n + 1):
                for lo in {(n - w) // 2, (n - w + 1) // 2}:
                    if ((full - mass(lo, min(n, lo + w))) << L) <= full:
                        return w
        rows = []
        for L in Ls:
            if L >= n:
                continue
            dl, wo, dl1 = dlow(L), wopt(L), dlow(L + 1)
            a, hi = window(n, sqrt(n * (L + 2)))
            check(f"E5 sandwich n={n} L={L}", dl <= wo <= dl1)
            rows.append(f"L={L}: D_low {dl}, w_opt {wo}, D_low(L+1) {dl1}, w_post {hi - a}, sqrt(nL) {sqrt(n * L):.0f}")
        say(f"  n = {n}: " + "; ".join(rows))


def H2(p):
    return 0.0 if p <= 0 or p >= 1 else -p * log2(p) - (1 - p) * log2(1 - p)


def log2R_upper(n, w):
    """upper bound on log2 sum_{k<=w} C(n,k) 3^k (terms increase in k for k <= (3n-1)/4)"""
    if w >= (3 * n - 1) // 4:
        return 2.0 * n
    return log2(w + 1) + (lgamma(n + 1) - lgamma(w + 1) - lgamma(n - w + 1)) / log(2) + w * log2(3)


def post_degree(n, d, L):
    tot, ws = 0, []
    for j in range(d):
        h = isqrt(n * (L + 2))  # n even: integers within sqrt(n(L+2)) of n/2
        a, hi = max(0, n // 2 - h), min(n, n // 2 + h)
        w = hi - a
        ws.append(w)
        tot += w
        L = L + 1 + ceil(log2R_upper(n, w))
    return tot, ws


def E6():
    say("E6  degree arithmetic, post's parameters: half-width sqrt(n(L+2)), L' = L + 1 + ceil(log2 R) (R bounded above)")
    for e in (20, 30, 40, 60, 100):
        n = 2 ** e
        parts = []
        for d in (1, 2, 3, 4):
            tot, ws = post_degree(n, d, e * e)
            if tot >= n:
                parts.append(f"d={d}: vacuous (>= n)")
            else:
                parts.append(f"d={d}: n^{log2(tot) / e:.3f}, D/(n^(1-2^-d) log2 n) = {tot / (n ** (1 - 2 ** -d) * e):.2f}")
        say(f"  n = 2^{e}, L = {e * e}: " + "; ".join(parts))
    for d in (2, 3, 4, 5):
        e = next(e for e in range(4, 1000) if post_degree(2 ** e, d, e * e)[0] < 2 ** e)
        say(f"  d = {d}: total degree first below n at n = 2^{e}")
    say("  eps_{d,p} (degree <= pn, error 2^(-eps n)); asymptotic relative recursion, lambda = L/n:")
    say("    post:  omega = 2 sqrt(lambda), lambda' = lambda + H2(omega) + omega log2 3;"
        "  sharpened (mine): omega = sqrt(2 ln2 lambda) (exact Hoeffding constant), lambda' = lambda + H2(omega)"
        " (distinct children only)")

    def total(lam, d, mode):
        s, l = 0.0, lam
        for j in range(d):
            om = 2 * sqrt(l) if mode == "post" else sqrt(2 * log(2) * l)
            if om >= 1 or (j < d - 1 and om >= 0.5):
                return inf
            s += om
            l = l + H2(om) + (om * log2(3) if mode == "post" else 0.0)
        return s

    for p in (0.5, 0.25, 0.1):
        row = []
        for d in (1, 2, 3, 4):
            vals = []
            for mode in ("post", "sharp"):
                lo, hi = 0.0, 1.0
                for _ in range(200):
                    mid = (lo + hi) / 2
                    if total(mid, d, mode) <= p:
                        lo = mid
                    else:
                        hi = mid
                vals.append(lo)
            row.append(f"d={d}: {vals[0]:.3g} / {vals[1]:.3g}")
        say(f"    p = {p}: " + "; ".join(row) + f"   [d=1 optimum 1 - H2((1+p)/2) = {1 - H2((1 + p) / 2):.3g}]")


def E7():
    say("E7  one-level constructions (mine), n = 12: (a) symmetric P = e_d(x) mod 2, d = 2, 3, via uniform shifts in Z_4;"
        " (b) sparse P with M monomials via one mask per monomial")
    n = 12
    cu = Cube(n)
    rng = random.Random(77)
    q = 4
    for d in (2, 3):
        G = frozenset(sum(1 << i for i in c) for c in itertools.combinations(range(n), d))
        sg = 1 - 2 * cu.poly(G)
        per = all((comb(m1, d) - comb(m2, d)) % 2 == 0 for m1 in range(64) for m2 in range(64) if (m1 - m2) % q == 0)
        check(f"E7 periodic d={d}", per)
        # exact law of V = sum_j v_j, v_j uniform on 0..q-1
        law = [1]
        for _ in range(n):
            nl = [0] * (len(law) + q - 1)
            for v, cnt in enumerate(law):
                for s in range(q):
                    nl[v + s] += cnt
            law = nl
        mean = n * (q - 1) / 2
        for t in (3.0, 5.0):
            a, hi = max(0, ceil(mean - t)), min(n * (q - 1), floor(mean + t))
            w = hi - a
            tl = 1 - sum(law[a:hi + 1]) / q ** n
            okw = oddok = True
            maxdeg = 0
            wrongfrac = []
            outfrac = []
            for s in range(400):
                rho = [rng.randrange(q) for _ in range(n)]
                V = np.zeros(cu.N, dtype=np.int64)
                for j in range(n):
                    V += (cu.bit[j] + rho[j]) % q
                srho = sum(rho)
                f = [1 - 2 * (comb((vv - srho) % q, d) % 2) for vv in range(a, hi + 1)]
                diffs, row = [], list(f)
                for k in range(w + 1):
                    diffs.append(row[0])
                    row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
                ptab = np.array([sum(diffs[k] * gbinom(vv - a, k) for k in range(w + 1)) for vv in range(n * (q - 1) + 1)],
                                dtype=object)
                Q = ptab[V]
                inw = (V >= a) & (V <= hi)
                okw &= bool(np.all(Q[inw] == sg[inw]))
                oddok &= bool(np.all(Q % 2 == 1))
                if s < 6:
                    F = cu.mobius(Q)
                    nz = np.array([v != 0 for v in F])
                    maxdeg = max(maxdeg, int(cu.pc[nz].max()))
                wrongfrac.append(float((Q != sg).mean()))
                outfrac.append(float((~inw).mean()))
            check(f"E7a d={d} t={t}", okw and oddok and maxdeg <= w)
            say(f"  (a) e_{d}, half-width {t}: window [{a},{hi}] of V in [0,{n * (q - 1)}], w = {w}: Q = (-1)^P on the window"
                f" {okw}, odd everywhere {oddok} (400 samples), multilinear degree {maxdeg} <= w (6 samples);"
                f" exact P[V outside] per x {tl:.4f}; mean over samples of the fraction of x outside {np.mean(outfrac):.4f},"
                f" wrong {np.mean(wrongfrac):.4f} (per-sample range {min(wrongfrac):.3f}..{max(wrongfrac):.3f})")
    d = 3
    for M in (12, 20):
        mons = set()
        while len(mons) < M:
            mons.add(sum(1 << i for i in rng.sample(range(n), d)))
        G = frozenset(mons)
        sg = 1 - 2 * cu.poly(G)
        for t in (2.0, 3.0):
            a, hi = window(M, t)
            w = hi - a
            cs = coeffs_fast(a, w)
            ok, maxdeg = True, 0
            for s in range(6):
                r = [rng.getrandbits(1) for _ in range(M)]
                T = np.zeros(cu.N, dtype=np.int64)
                for mm, rr in zip(sorted(G), r):
                    T += cu.mono(mm) ^ rr
                s0 = -1 if sum(r) % 2 else 1
                Q = np.array([s0 * pval(cs, tt) for tt in range(M + 1)], dtype=object)[T]
                inw = (T >= a) & (T <= hi)
                ok &= bool(np.all(Q[inw] == sg[inw])) and bool(np.all(Q % 2 == 1))
                F = cu.mobius(Q)
                nz = np.array([v != 0 for v in F])
                maxdeg = max(maxdeg, int(cu.pc[nz].max()))
            check(f"E7b M={M} t={t}", ok and maxdeg <= d * w)
            say(f"  (b) {M} random cubic monomials, window [{a},{hi}] of Bin({M},1/2), w = {w}: correct on window and odd: {ok};"
                f" multilinear degree {maxdeg} <= d*w = {d * w}; failure prob per x {tail(M, a, hi):.4f}")


if __name__ == "__main__":
    secs = sys.argv[1:] or ["E1", "E2", "E3", "E4", "E5", "E6", "E7"]
    for s in secs:
        globals()[s]()
        say(f"  [{s} done at {time.time() - T0:.0f}s]")
    say(f"FAILS: {FAILS if FAILS else 'none'}")
    sys.exit(1 if FAILS else 0)
