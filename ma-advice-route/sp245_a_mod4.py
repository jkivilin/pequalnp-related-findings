#!/usr/bin/env python3
"""Side project 245, script a: mod-4 degree lemmas, k-space degrees, rank law.

Symmetric binary m x m matrices, variables x_(i,j) for i <= j (n = m(m+1)/2).
Checks, by exhaustive enumeration:
  (1) GF(2) ANF degree of [rank >= j] for every j (claims: j = m-1 -> <= m+1,
      j < m-1 -> <= D_k = k m - C(k,2) with k = m-j+1; det -> m);
  (2) Z/4 Moebius transforms of K = |ker S| mod 4 and G = det bit: degree <= m+1;
      K + G has only even Z/4 coefficients and (K+G)/2 mod 2 equals the ANF of [rank >= m-1];
  (3) involution-pair structure behind the G lift (2^(c-1) pairs per union, c = 1 unions
      use <= m+1 variables) and the lift sum(m_sigma) + 2 sum_(c=1 unions) x^U == G mod 4;
  (4) k-space containment: S V = 0 is exactly k m - C(k,2) independent equations, and
      Gaussian binomials [t,k]_2 are odd;
  (5) rank distribution vs p(m), q_t closed form, ratio recursion, p recursion and
      MacWilliams' count (formula from memory).
Usage: a_mod4.py MMAX   (default 6; 7 takes a few minutes and ~3 GB)
"""
import sys
import itertools
from fractions import Fraction
import numpy as np


def pairs_of(m):
    return [(i, j) for i in range(m) for j in range(i, m)]


def rank_arrays(m, X):
    """X: uint32 array of point indices. Returns (rank uint8) via vectorised GF(2) elimination."""
    P = pairs_of(m)
    idx = {p: v for v, p in enumerate(P)}
    rows = []
    for i in range(m):
        r = np.zeros(X.shape, dtype=np.uint8)
        for j in range(m):
            v = idx[(min(i, j), max(i, j))]
            r |= (((X >> np.uint32(v)) & np.uint32(1)).astype(np.uint8) << np.uint8(j))
        rows.append(r)
    rank = np.zeros(X.shape, dtype=np.uint8)
    used = [np.zeros(X.shape, dtype=bool) for _ in range(m)]
    for c in range(m):
        bit = np.uint8(1 << c)
        found = np.zeros(X.shape, dtype=bool)
        piv = np.zeros(X.shape, dtype=np.uint8)
        pidx = np.full(X.shape, 255, dtype=np.uint8)
        for i in range(m):
            has = (rows[i] & bit) != 0
            newp = has & ~found & ~used[i]
            piv = np.where(newp, rows[i], piv)
            pidx = np.where(newp, np.uint8(i), pidx)
            used[i] |= newp
            found |= newp
        for i in range(m):
            has = (rows[i] & bit) != 0
            el = has & (pidx != i)
            rows[i] = np.where(el, rows[i] ^ piv, rows[i])
        rank += found.astype(np.uint8)
    return rank


def all_ranks(m):
    n = m * (m + 1) // 2
    N = 1 << n
    out = np.empty(N, dtype=np.uint8)
    CH = 1 << min(n, 22)
    for s in range(0, N, CH):
        X = np.arange(s, s + CH, dtype=np.uint32)
        out[s:s + CH] = rank_arrays(m, X)
    return out


def popcounts(n):
    N = 1 << n
    t = np.array([bin(i).count('1') for i in range(1 << 14)], dtype=np.uint8)
    pc = np.empty(N, dtype=np.uint8)
    CH = 1 << min(n, 22)
    for s in range(0, N, CH):
        X = np.arange(s, s + CH, dtype=np.uint32)
        pc[s:s + CH] = t[X & np.uint32(0x3fff)] + t[X >> np.uint32(14)]
    return pc


def anf2(a, n):
    a = a.copy()
    for v in range(n):
        a3 = a.reshape(-1, 2, 1 << v)
        a3[:, 1, :] ^= a3[:, 0, :]
    return a


def moeb4(a, n):
    a = a.copy() & np.uint8(3)
    for v in range(n):
        a3 = a.reshape(-1, 2, 1 << v)
        a3[:, 1, :] = (a3[:, 1, :] - a3[:, 0, :]) & np.uint8(3)
    return a


def degree(coef, pc):
    nz = coef != 0
    if not nz.any():
        return -1
    return int(pc[nz].max())


def gauss_binom2(t, k):
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (t - i)) - 1
        den *= (1 << (k - i)) - 1
    assert num % den == 0
    return num // den


def gf2_rank(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def subspaces(m, k):
    """All k-dim subspaces of F_2^m, as tuples of basis vectors (one RREF basis each)."""
    res = []
    for piv in itertools.combinations(range(m), k):
        free = [[c for c in range(piv[i] + 1, m) if c not in piv] for i in range(k)]
        nfree = sum(len(f) for f in free)
        for bits in range(1 << nfree):
            B = []
            pos = 0
            for i in range(k):
                v = 1 << piv[i]
                for c in free[i]:
                    if (bits >> pos) & 1:
                        v |= 1 << c
                    pos += 1
                B.append(v)
            res.append(tuple(B))
    assert len(res) == gauss_binom2(m, k)
    return res


def involutions(m):
    out = []

    def rec(rem, cur):
        if not rem:
            out.append(tuple(cur))
            return
        i = rem[0]
        rest = rem[1:]
        rec(rest, cur + [(i, i)])
        for t, j in enumerate(rest):
            rec(rest[:t] + rest[t + 1:], cur + [(i, j)])
    rec(list(range(m)), [])
    return out


def overlay_components(s1, s2, m):
    """Nontrivial components of the overlay of two involutions (as sets of loops/edges)."""
    common = s1 & s2
    rem = (s1 | s2) - common
    verts = set()
    for (i, j) in rem:
        verts.add(i)
        verts.add(j)
    parent = {v: v for v in verts}

    def f(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for (i, j) in rem:
        parent[f(i)] = f(j)
    return len({f(v) for v in verts})


def check_involution_pairs(m, results):
    inv = involutions(m)
    mons = [frozenset(s) for s in inv]
    assert len(set(mons)) == len(mons)
    cnt = {}
    comp = {}
    for a in range(len(mons)):
        for b in range(a + 1, len(mons)):
            U = mons[a] | mons[b]
            c = overlay_components(mons[a], mons[b], m)
            cnt[U] = cnt.get(U, 0) + 1
            if U in comp:
                assert comp[U] == c
            comp[U] = c
    ok = all(cnt[U] == 2 ** (comp[U] - 1) for U in cnt)
    maxc1 = max(len(U) for U in cnt if comp[U] == 1)
    maxall = max(len(U) for U in cnt)
    results.append((m, len(inv), len(cnt), ok, maxc1, maxall))
    return inv, cnt, comp


def p_closed(m):
    r = Fraction(1)
    for i in range(1, m + 1, 2):
        r *= 1 - Fraction(1, 2 ** i)
    return r


def q_closed(m, t):
    r = p_closed(m - t)
    for i in range(1, t + 1):
        r *= (1 - Fraction(1, 2 ** (m - i + 1))) / (2 ** i - 1)
    return r


def macwilliams(n, r):
    """Number of symmetric n x n binary matrices of rank r (MacWilliams 1969, from memory)."""
    v = Fraction(1)
    for i in range(1, r // 2 + 1):
        v *= Fraction(4 ** i, 4 ** i - 1)
    for i in range(r):
        v *= 2 ** (n - i) - 1
    assert v.denominator == 1
    return int(v)


def main():
    MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    allok = True

    # (5a) closed forms, all m <= 64 (pure rationals)
    for m in range(0, 65):
        tot = sum(q_closed(m, t) for t in range(m + 1))
        if tot != 1:
            print("FAIL q_t sum", m)
            allok = False
        for t in range(1, m + 1):
            ratio = q_closed(m, t) / q_closed(m, t - 1)
            ev = 1 if (m - t + 1) % 2 == 0 else 0
            want = (1 - Fraction(ev, 2 ** (m - t + 1))) / (2 ** t - 1)
            if ratio != want:
                print("FAIL ratio", m, t)
                allok = False
        if m >= 2:
            if p_closed(m) != (p_closed(m - 1) + q_closed(m - 1, 1)) / 2:
                print("FAIL p recursion", m)
                allok = False
            if q_closed(m - 1, 1) != p_closed(m - 2) * (1 - Fraction(1, 2 ** (m - 1))):
                print("FAIL q1 subst", m)
                allok = False
        for t in range(m + 1):
            mw = Fraction(macwilliams(m, m - t), 2 ** (m * (m + 1) // 2))
            if mw != q_closed(m, t):
                print("FAIL MacWilliams vs closed form", m, t)
                allok = False
    print("closed forms m<=64: sum q_t = 1, ratio recursion, p recursion, MacWilliams agree:", allok)

    # (4b) Gaussian binomial parity
    gb_ok = all(gauss_binom2(t, k) % 2 == 1 for t in range(0, 65) for k in range(0, t + 1))
    print("[t,k]_2 odd for 0<=k<=t<=64:", gb_ok)
    allok &= gb_ok

    # (3) involution pairs
    invres = []
    for m in range(2, 9):
        check_involution_pairs(m, invres)
    for (m, ni, nu, ok, maxc1, maxall) in invres:
        print(f"involution pairs m={m}: {ni} involutions, {nu} unions, count==2^(c-1): {ok}, "
              f"max vars c=1: {maxc1} (<= m+1={m+1}: {maxc1 <= m + 1}), max vars any: {maxall}")
        allok &= ok and maxc1 <= m + 1

    # (4a) k-space equation counts
    for m in range(2, 8):
        P = pairs_of(m)
        idx = {p: v for v, p in enumerate(P)}
        line = []
        for k in range(1, m + 1):
            ranks = set()
            for B in subspaces(m, k):
                forms = []
                for v in B:
                    for i in range(m):
                        f = 0
                        for j in range(m):
                            if (v >> j) & 1:
                                f |= 1 << idx[(min(i, j), max(i, j))]
                        forms.append(f)
                ranks.add(gf2_rank(forms))
            want = k * m - k * (k - 1) // 2
            ok = ranks == {want}
            allok &= ok
            line.append(f"k={k}:{sorted(ranks)}{'ok' if ok else 'FAIL(want ' + str(want) + ')'}")
        print(f"k-space equations m={m}: " + " ".join(line))

    # (1)(2)(5b) exhaustive
    for m in range(3, MMAX + 1):
        n = m * (m + 1) // 2
        rk = all_ranks(m)
        pc = popcounts(n)
        N = 1 << n
        counts = np.bincount(rk, minlength=m + 1)
        # rank law
        law_ok = True
        for t in range(m + 1):
            if Fraction(int(counts[m - t]), N) != q_closed(m, t):
                law_ok = False
        print(f"m={m}: n={n}, rank counts (rank 0..m) {counts.tolist()}; "
              f"p(m)={p_closed(m)} exact={Fraction(int(counts[m]), N)}; q_t closed form agrees: {law_ok}")
        allok &= law_ok
        # threshold degrees
        degs = []
        for j in range(1, m + 1):
            ind = (rk >= j).astype(np.uint8)
            d = degree(anf2(ind, n), pc)
            k = m - j + 1
            if j == m:
                claim = m
            elif k == 2:
                claim = m + 1
            else:
                claim = k * m - k * (k - 1) // 2
            ok = d <= claim
            allok &= ok
            degs.append((j, k, d, claim, ok))
        print(f"m={m}: ANF degree of [rank>=j] (j,k,exact,claimed bound,ok): {degs}")
        # mod-4 lifts
        null = np.uint8(m) - rk
        K4 = np.where(null >= 2, np.uint8(0), np.where(null == 1, np.uint8(2), np.uint8(1))).astype(np.uint8)
        G = (rk == m).astype(np.uint8)
        cK = moeb4(K4, n)
        cG = moeb4(G, n)
        dK = degree(cK, pc)
        dG = degree(cG, pc)
        cs = (cK + cG) & np.uint8(3)
        even = bool(((cs & np.uint8(1)) == 0).all())
        half = (cs >> np.uint8(1)) & np.uint8(1)
        ind = (rk >= m - 1).astype(np.uint8)
        a_ind = anf2(ind, n)
        same = bool((half == a_ind).all())
        # pointwise (K+G)/2 mod 2 == indicator
        pw = bool(((((K4 + G) >> np.uint8(1)) & np.uint8(1)) == ind).all())
        # explicit G lift from involution pairs (m <= 6 only: dense build)
        glift_ok = None
        if m <= 6:
            P = pairs_of(m)
            idx = {p: v for v, p in enumerate(P)}
            inv, cnt, comp = check_involution_pairs(m, [])
            lift = np.zeros(N, dtype=np.uint8)
            for s in inv:
                mask = 0
                for (i, j) in s:
                    mask |= 1 << idx[(i, j)]
                lift[mask] = (lift[mask] + 1) & 3
            for U, c in comp.items():
                if c == 1:
                    mask = 0
                    for (i, j) in U:
                        mask |= 1 << idx[(i, j)]
                    lift[mask] = (lift[mask] + 2) & 3
            glift_ok = bool((lift == cG).all())
            allok &= glift_ok
        ok = dK <= m + 1 and dG <= m + 1 and even and same and pw
        allok &= ok
        print(f"m={m}: Z/4 degree K={dK}, G={dG} (claim <= {m+1}); K+G coeffs all even: {even}; "
              f"(K+G)/2 mod 2 == ANF[rank>=m-1]: {same}; pointwise identity: {pw}; "
              f"explicit involution-pair G lift == Moebius: {glift_ok}")
        # also: plain GF(2) degree of the K bit-1 (nullity==1) and of K mod 4 low bit
        del rk, pc, K4, G, cK, cG, cs, half, ind, a_ind
    print("ALL PASS" if allok else "SOME FAIL")


if __name__ == "__main__":
    main()
