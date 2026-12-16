#!/usr/bin/env python3
"""S6: in the side-project-333 partial-fraction basis, how many patterns J(d) of U_S are realised
with d = b/a (a = 1_S, b = 1_T), i.e. give a common image, and how many give rank one?
Also a random search over basis changes that keep every block flag (so every pattern J(d) of the
construction is kept): level-c vectors of a block may be mixed invertibly among themselves and get
any combination of lower-level vectors of the same block added.
Usage: python3 -I s6_patterns.py N TRIALS"""
import sys, os, random
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf2n import GF, Coords, rank  # noqa
from partners import best_divisor, partial_fraction_basis, span_key, analyse  # noqa
import io, contextlib


def classes(F, u):
    """for each m-set S: number of T with U_T in K* U_S (pattern class size, incl. S), and number
    of T != S with U_T = (1_T / 1_S) U_S (common image)"""
    n, m = F.n, F.n // 2
    sets = list(combinations(range(n), m))
    one = {}
    keyU = {}
    for S in sets:
        a = 0
        for s in S:
            a ^= u[s]
        one[S] = a
        keyU[S] = span_key([u[s] for s in S])
    # normalised class key: U scaled so that it contains 1? use orbit: c*U for c = inverse of each element
    res = []
    lookup = {keyU[S]: S for S in sets}
    for S in sets:
        US = [u[s] for s in S]
        # class: all d with d U_S = some U_T: test d = x / y for x in U_T basis... brute force over d
        cls = set()
        img = 0
        for T in sets:
            if T == S:
                continue
            d = F.mul(one[T], F.inv(one[S]))
            if span_key([F.mul(d, x) for x in US]) == keyU[T]:
                img += 1
        res.append((S, img))
    return res


def pattern_count(F, u, S):
    n, m = F.n, F.n // 2
    US = [u[s] for s in S]
    keys = {}
    for T in combinations(range(n), m):
        keys[span_key([u[t] for t in T])] = T
    found = set()
    for d in range(1, 1 << n):
        k = span_key([F.mul(d, x) for x in US])
        if k in keys:
            found.add(keys[k])
    return len(found)


def flag_blocks(places, mult):
    """list of blocks; each block = list of levels; each level = list of basis indices"""
    blocks, idx = [], 0
    for (pl, d), a in zip(places, mult):
        if a == 0:
            continue
        if pl == 'inf':
            blocks.append([[idx + r] for r in range(a)])
            idx += a
        else:
            lv = []
            for c in range(a):
                lv.append(list(range(idx, idx + d)))
                idx += d
            blocks.append(lv)
    return blocks


def random_flag_change(F, u, blocks, rng):
    v = list(u)
    for blk in blocks:
        for li, lev in enumerate(blk):
            while True:
                M = [rng.getrandbits(len(lev)) for _ in lev]
                if rank(M) == len(lev):
                    break
            lower = [i for l2 in blk[:li] for i in l2]
            for row, tgt in zip(M, lev):
                x = 0
                for k, src in enumerate(lev):
                    if (row >> k) & 1:
                        x ^= u[src]
                for i in lower:
                    if rng.getrandbits(1):
                        x ^= u[i]
                v[tgt] = x
    return v


def main():
    n, trials = int(sys.argv[1]), int(sys.argv[2])
    F = GF(n)
    (D, mult), places = best_divisor(n)
    u = partial_fraction_basis(F, places, mult)
    blocks = flag_blocks(places, mult)
    S0 = tuple(sorted(i for blk in blocks for lev in blk[:1] for i in lev))[: n // 2]
    res = classes(F, u)
    print(f"n={n} D(E)={D}: centres with a common-image partner: {sum(1 for S, i in res if i)} of {len(res)};"
          f" common-image pairs total {sum(i for S, i in res)}", flush=True)
    best = -1
    rng = random.Random(77)
    for t in range(trials):
        v = random_flag_change(F, u, blocks, rng) if t else u
        if rank(v) != n:
            continue
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            pc = analyse(F, v, 'x')
        tot = sum(a + b for a, b in pc)
        ci = sum(i for S, i in classes(F, v)) if n <= 8 else None
        if tot > best:
            best = tot
            print(f"  trial {t}: rank-one pairs {tot}, max/centre {max(a + b for a, b in pc)},"
                  f" common-image pairs (any rank) {ci}", flush=True)
    print(f"  best rank-one total over {trials} flag-preserving variants: {best}")


if __name__ == '__main__':
    main()
