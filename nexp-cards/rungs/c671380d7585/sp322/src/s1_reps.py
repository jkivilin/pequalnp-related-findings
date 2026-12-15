#!/usr/bin/env python3
"""S1: expensive checks on class representatives produced by s1_small.c (m <= 5).

For each representative word f of RM(r,m) (bitmask over F_2^m):
  t      = codim of the affine hull of supp f (= number of independent affine-linear factors)
  vc     = least codim of a flat of F_2^m disjoint from supp f (vanishing flat), 0 if f == 0
  vcore  = least codim, inside the affine hull A of supp f, of a flat F <= A disjoint from supp f
  lh     = (w - imb) / M: ratio of f restricted to the lightest non-trivial hyperplane, M = 2^(m-r)
  N[c]   = least number of flats of codim >= max(0, r-c) covering supp f, c = 0..4 (exact)
All values are checked to agree on the (up to 3) representatives of a class.
Usage: python3 -I s1_reps.py FILE...   (files: data/s1_m*_r*.txt)
"""
import sys
from itertools import combinations


def subspaces(m):
    """All linear subspaces of F_2^m as frozensets of vectors."""
    seen = {frozenset([0])}
    frontier = [frozenset([0])]
    while frontier:
        nxt = []
        for U in frontier:
            for v in range(1, 1 << m):
                if v in U:
                    continue
                W = frozenset(list(U) + [u ^ v for u in U])
                if W not in seen:
                    seen.add(W)
                    nxt.append(W)
        frontier = nxt
    return seen


def all_flats(m):
    """dict dim -> list of flats as bitmasks."""
    out = {}
    for U in subspaces(m):
        d = len(U).bit_length() - 1
        masks = set()
        for x0 in range(1 << m):
            mk = 0
            for u in U:
                mk |= 1 << (x0 ^ u)
            masks.add(mk)
        out.setdefault(d, []).extend(sorted(masks))
    return out


def pts(mask):
    return [x for x in range(mask.bit_length()) if mask >> x & 1]


def hull_mask(f, m, flats):
    """Smallest flat containing supp f."""
    best = None
    for d in range(m + 1):
        for F in flats[d]:
            if f & ~F == 0:
                return F, d
    return best


def min_cover(S, cands):
    """Exact minimum number of sets from cands (bitmasks) covering S (bitmask)."""
    cands = [c & S for c in cands if c & S]
    # remove dominated
    cands = sorted(set(cands), key=lambda c: -bin(c).count("1"))
    keep = []
    for c in cands:
        if not any((c | k) == k for k in keep):
            keep.append(c)
    cands = keep
    by_pt = {p: [c for c in cands if c >> p & 1] for p in pts(S)}

    def rec(unc, k):
        if unc == 0:
            return True
        if k == 0:
            return False
        p = min(pts(unc), key=lambda q: len(by_pt[q]))
        for c in by_pt[p]:
            if rec(unc & ~c, k - 1):
                return True
        return False

    k = 1
    while not rec(S, k):
        k += 1
    return k


def analyse(f, m, r, flats):
    N = 1 << m
    full = (1 << N) - 1
    w = bin(f).count("1")
    M = 1 << (m - r)
    A, dA = hull_mask(f, m, flats)
    t = m - dA
    vc = None
    for d in range(m, -1, -1):
        if any(F & f == 0 for F in flats[d]):
            vc = m - d
            break
    vcore = None
    for d in range(dA, -1, -1):
        if any((F & ~A) == 0 and F & f == 0 for F in flats[d]):
            vcore = dA - d
            break
    # Fourier imbalance over hyperplanes not containing / disjoint from the hull
    imb = 0
    for l in range(1, N):
        s = sum(1 if bin(l & x).count("1") % 2 == 0 else -1 for x in pts(f))
        if abs(s) < w:
            imb = max(imb, abs(s))
    lh = (w - imb) / M
    Nc = []
    for c in range(5):
        cod = max(0, r - c)
        Nc.append(min_cover(f, flats[m - cod]))
    return dict(w=w, ratio=w / M, t=t, vc=vc, vcore=vcore, imb=imb, lh=lh, N=tuple(Nc))


def main():
    flats_cache = {}
    rows = []
    for fn in sys.argv[1:]:
        for line in open(fn):
            parts = line.split()
            m, r = int(parts[0]), int(parts[1])
            kv = dict(p.split("=") for p in parts[2:7])
            reps = [int(x, 16) for x in parts[parts.index("reps") + 1:]]
            if m not in flats_cache:
                flats_cache[m] = all_flats(m)
            res = [analyse(f, m, r, flats_cache[m]) for f in reps]
            same = all(x == res[0] for x in res)
            d = res[0]
            rows.append((m, r, int(kv["deg"]), d, int(kv["count"]), same, reps[0]))
    rows.sort(key=lambda z: (z[0], z[1], z[3]["ratio"], z[2]))
    print("m r deg  w  ratio  t vc vcore  lh(ratio of lightest hyperplane)  N[c=0..4]  count  repsagree rep")
    for m, r, deg, d, cnt, same, rep in rows:
        print(f"{m} {r} {deg:3d} {d['w']:3d} {d['ratio']:5.2f} {d['t']:2d} {d['vc']!s:>2} {d['vcore']!s:>2} "
              f"{d['lh']:5.2f}  {d['N']}  {cnt:9d}  {same}  {rep:x}")


if __name__ == "__main__":
    main()
