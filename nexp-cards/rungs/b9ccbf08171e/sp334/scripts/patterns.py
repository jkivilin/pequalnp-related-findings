#!/usr/bin/env python3
"""Exhaustive enumeration of ratio-field patterns on a 4-set of basis vectors.

Pair (a,b) gets label f_ab = degree over F2 of the field F2(u_a/u_b), a divisor of n.
Necessary conditions for T(u_1,u_2,u_3,u_4) != 0 under the hypothesis H(u) of card b9ccbf08171e:
  (tri)  in every triangle a,b,c: f_ab | lcm(f_ac, f_cb)   (u_a/u_b = (u_a/u_c)(u_c/u_b))
  (opp)  opposite pairs are incomparable: neither label divides the other
         (opposite-ratio exclusion: if u_l/u_k lies in F2(u_i/u_j) then T(u_i,u_j,u_k,u_l) = 0)
  (lab)  f_ab > 1 (distinct basis vectors), and f_ab < n (index 1 is a special case of (opp));
         with --a2 also n / f_ab >= 3 (an alternating balanced form over a subfield of index 2
         with u_i in its radical vanishes).
  (adj)  with --adj: adjacent pairs are incomparable too (radical lemma L5: rad B_ij is an
         F_ij-subspace containing u_i, so u_k/u_i in F_ij kills the 4-set).
Usage: python3 -I patterns.py NMIN NMAX [--a2|--noa2] [--adj] [--even] [--show K]
"""
import sys
from math import gcd
from itertools import product

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
IDX = {p: i for i, p in enumerate(PAIRS)}
TRI = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
OPP = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def lcm(a, b):
    return a * b // gcd(a, b)


def e(a, b):
    return IDX[(min(a, b), max(a, b))]


def patterns(n, a2, adj=False):
    labels = [d for d in range(2, n) if n % d == 0 and (not a2 or n // d >= 3)]
    # checks attached to the last edge index they need (edges assigned in PAIRS order)
    checks = [[] for _ in range(6)]
    incomp = list(OPP)
    if adj:
        incomp = [(p, q) for a, p in enumerate(PAIRS) for q in PAIRS[a + 1:]]
    for (i, j), (k, l) in incomp:
        x, y = e(i, j), e(k, l)
        checks[max(x, y)].append(('opp', x, y))
    for a, b, c in TRI:
        for (p, q, r) in ((a, b, c), (a, c, b), (b, c, a)):
            t = (e(p, q), e(p, r), e(r, q))
            checks[max(t)].append(('tri',) + t)
    out = []
    f = [0] * 6

    def ok(pos):
        for ch in checks[pos]:
            if ch[0] == 'opp':
                x, y = f[ch[1]], f[ch[2]]
                if x % y == 0 or y % x == 0:
                    return False
            else:
                if lcm(f[ch[2]], f[ch[3]]) % f[ch[1]] != 0:
                    return False
        return True

    def rec(pos):
        if pos == 6:
            out.append(tuple(f))
            return
        for d in labels:
            f[pos] = d
            if ok(pos):
                rec(pos + 1)

    rec(0)
    return labels, out


def main():
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    a2 = '--noa2' not in sys.argv
    adj = '--adj' in sys.argv
    even = '--even' in sys.argv
    show = 0
    if '--show' in sys.argv:
        show = int(sys.argv[sys.argv.index('--show') + 1])
    print(f"# patterns.py n in [{nmin},{nmax}] a2={a2} adj={adj} even_only={even}")
    print("# labels in order of pairs 12 13 14 23 24 34")
    for n in range(nmin, nmax + 1):
        if even and n % 2:
            continue
        labels, out = patterns(n, a2, adj)
        if out or show:
            print(f"n={n} labels={labels} surviving={len(out)}", flush=True)
            for f in out[:show]:
                print("   ", f)
    print("# done")


if __name__ == '__main__':
    main()
