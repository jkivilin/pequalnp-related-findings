#!/usr/bin/env python3
"""S1: exact numerical check of the family F_i(x,y) = x_i * Q(y), Q(y) = sum_{j<m} y_{2j} y_{2j+1},
m = n // 2 (0-indexed bits; equals the reply's sum_{j=1..m} y_{2j-1} y_{2j}).

For each n: (1) for every nonzero a, the normalized Walsh absolute sum of (-1)^(a.F) on 2n bits,
compared with 1 + 2^m - 2^-m; also which alpha-classes carry weight; (2) the GF(2) degree of the
graph indicator [z = F(x,y)] on 3n bits via a Moebius transform, its count of top-degree monomials,
and the full monomial count; (3) the GF(2) degree of each coordinate F_i.
All arithmetic is in integers (numpy int64 / uint8, values far below 2^63) or Fractions.
Usage: python3 -I s1_numerics.py NMAX
"""
import sys
from fractions import Fraction
import numpy as np


def popcount(v):
    v = v.astype(np.uint64)
    c = np.zeros(v.shape, dtype=np.int64)
    while True:
        nz = v != 0
        if not nz.any():
            return c
        c += (v & np.uint64(1)).astype(np.int64)
        v >>= np.uint64(1)


def parity(v):
    return popcount(v) & 1


def fwht(a):
    """Unnormalized Walsh-Hadamard transform, exact on int64."""
    a = a.copy()
    N = a.shape[0]
    h = 1
    while h < N:
        b = a.reshape(-1, 2, h)
        s = b[:, 0, :] + b[:, 1, :]
        d = b[:, 0, :] - b[:, 1, :]
        b[:, 0, :] = s
        b[:, 1, :] = d
        h *= 2
    return a


def moebius(a):
    """ANF coefficients over GF(2) of the truth table a (uint8, 0/1)."""
    a = a.copy()
    N = a.shape[0]
    h = 1
    while h < N:
        b = a.reshape(-1, 2, h)
        b[:, 1, :] ^= b[:, 0, :]
        h *= 2
    return a


def family(n):
    m = n // 2
    N2 = 1 << (2 * n)
    u = np.arange(N2, dtype=np.int64)
    x = u & ((1 << n) - 1)
    y = u >> n
    q = np.zeros(N2, dtype=np.int64)
    for j in range(m):
        q ^= ((y >> (2 * j)) & 1) & ((y >> (2 * j + 1)) & 1)
    Fv = x * q  # F(x,y) as an n-bit integer: x if Q(y)=1 else 0
    return m, x, y, q, Fv


def check(n):
    m, x, y, q, Fv = family(n)
    N2 = 1 << (2 * n)
    target = Fraction(1) + Fraction(2) ** m - Fraction(1, 2 ** m)
    target_int = 4 ** n + 4 ** n * 2 ** m - 4 ** n // 2 ** m  # = 4^n * target, exact
    assert Fraction(target_int, 4 ** n) == target
    walsh_values = set()
    mismatches = []
    support_ok = True
    for a in range(1, 1 << n):
        f = parity(np.int64(a) & Fv)
        g = 1 - 2 * f
        W = fwht(g)
        s = int(np.abs(W).sum())
        walsh_values.add(Fraction(s, 4 ** n))
        if s != target_int:
            mismatches.append((a, Fraction(s, 4 ** n)))
        # support in alpha (x-frequency, low n bits of w): only alpha in {0, a} expected
        w = np.nonzero(W)[0]
        alphas = set(np.unique(w & ((1 << n) - 1)).tolist())
        if not alphas <= {0, a}:
            support_ok = False
    # graph indicator on 3n bits: v = x | y<<n | z<<2n
    N3 = 1 << (3 * n)
    G = np.zeros(N3, dtype=np.uint8)
    G[np.arange(N2, dtype=np.int64) | (Fv << (2 * n))] = 1
    assert int(G.sum()) == N2
    A = moebius(G)
    mons = np.nonzero(A)[0]
    pc = popcount(mons)
    gdeg = int(pc.max())
    top = int((pc == gdeg).sum())
    nmons = int(mons.shape[0])
    exp_nmons = 2 ** n + m * (3 ** n - 2 ** n)
    exp_top = m * (2 ** n - 1) if m >= 1 else 1
    # coordinate degrees on 2n bits
    cdeg = []
    for i in range(n):
        Ai = moebius(((Fv >> i) & 1).astype(np.uint8))
        nz = np.nonzero(Ai)[0]
        cdeg.append(int(popcount(nz).max()) if nz.size else -1)
    return dict(n=n, m=m, target=target, walsh_values=walsh_values, mismatches=mismatches,
                alpha_support_ok=support_ok, graph_deg=gdeg, claimed_bound=n + 2,
                top_monomials=top, exp_top=exp_top, n_monomials=nmons, exp_n_monomials=exp_nmons,
                coord_deg=sorted(set(cdeg)))


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    allok = True
    for n in range(1, nmax + 1):
        r = check(n)
        ok = (not r["mismatches"] and r["alpha_support_ok"] and r["graph_deg"] <= n + 2
              and r["top_monomials"] == r["exp_top"] and r["n_monomials"] == r["exp_n_monomials"])
        allok &= ok
        wv = ", ".join(str(v) for v in sorted(r["walsh_values"]))
        print(f"n={n} m={r['m']} parity{'(odd n, spare bit y_{n-1})' if n % 2 else ''}: "
              f"walsh_abs_sum over all {2**n-1} nonzero a = {{{wv}}} target 1+2^m-2^-m = {r['target']} "
              f"mismatches={len(r['mismatches'])} alpha_support_in_{{0,a}}={r['alpha_support_ok']}; "
              f"graph_deg={r['graph_deg']} (claimed <= {n+2}, card bound n+floor(log2 n) = "
              f"{n + (n.bit_length() - 1)}) top_monomials={r['top_monomials']} (expected {r['exp_top']}) "
              f"monomials={r['n_monomials']} (expected {r['exp_n_monomials']}); "
              f"coordinate_degrees={r['coord_deg']}; {'OK' if ok else 'MISMATCH'}", flush=True)
        if r["mismatches"]:
            print("  mismatches:", r["mismatches"][:20])
    print("ALL OK" if allok else "SOME MISMATCH")


if __name__ == "__main__":
    main()
