#!/usr/bin/env python3
# Side project 244: brute force of the rank-one geometry lemma and the case analysis of
# pjscruggs 20354148 over every linear space V of binary n x m matrices with max rank <= 2:
#   all subspaces of M_2x2, M_2x3, M_2x4, and all subspaces of M_3x3 with max rank <= 2.
# For each V: find every exact cover of R1 u {0} (R1 = rank-one points) by rank-one subspaces
# (<= 3 pairwise disjoint off zero, or 2 meeting in a line), verify the rank identities, and
# check that the post's branch handles V (price sums, exception lists, high counts).
import sys
import itertools
from fractions import Fraction as F
from multiprocessing import Pool

PR = {0: F(0), 1: F(1), 2: F('.831'), 3: F('.579')}
P = lambda c: PR[c] if c < 4 else F('.373')
PN = lambda k: F('.24') if k >= 5 else P(k)


def rank_gf2(mask, n, m):
    rows = [(mask >> (i * m)) & ((1 << m) - 1) for i in range(n)]
    r = 0
    for bit in range(m):
        piv = next((i for i in range(r, n) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(n):
            if i != r and rows[i] >> bit & 1:
                rows[i] ^= rows[r]
        r += 1
    return r


def span(basis):
    el = [0]
    for b in basis:
        el = el + [e ^ b for e in el]
    return el


def all_subspace_bases(N):
    for t in range(N + 1):
        for piv in itertools.combinations(range(N), t):
            ps = set(piv)
            free = [[q for q in range(p) if q not in ps] for p in piv]
            tf = sum(len(f) for f in free)
            for bits in range(1 << tf):
                rows, pos = [], 0
                for p, fr in zip(piv, free):
                    v = 1 << p
                    for q in fr:
                        if bits >> pos & 1:
                            v |= 1 << q
                        pos += 1
                    rows.append(v)
                yield rows


def is_subspace(S):
    return 0 in S and all((a ^ b) in S for a in S for b in S)


def dim_of(size):
    return size.bit_length() - 1


def analyze(elems, rk):
    """Return (ok, info) for the linear space V with element list elems."""
    V = frozenset(elems)
    k = dim_of(len(V))
    R1 = frozenset(e for e in V if rk[e] == 1)
    high = [e for e in V if rk[e] == 2]
    R1z = R1 | {0}
    # all rank-one subspaces W (dim >= 1) inside R1 u {0}
    subs = set()
    level = {frozenset((0, x)) for x in R1}
    while level:
        subs |= level
        nxt = set()
        for W in level:
            for y in R1:
                if y in W:
                    continue
                Wy = W | frozenset(w ^ y for w in W)
                if Wy <= R1z:
                    nxt.add(Wy)
        level = nxt - subs
    by = {}
    for W in subs:
        for x in W:
            if x:
                by.setdefault(x, []).append(W)
    covers = []  # list of tuples of subspaces
    if not R1:
        covers.append(())
    else:
        x0 = min(R1)
        for W1 in by[x0]:
            rest = R1 - W1
            if not rest:
                covers.append((W1,))
                continue
            x1 = min(rest)
            for W2 in by[x1]:
                if len(W1 & W2) != 1:
                    continue
                rest2 = rest - W2
                if not rest2:
                    covers.append((W1, W2))
                    continue
                x2 = min(rest2)
                for W3 in by[x2]:
                    if len(W3 & W1) == 1 and len(W3 & W2) == 1 and rest2 <= W3:
                        covers.append((W1, W2, W3))
    overlaps = []
    sl = list(subs)
    for i in range(len(sl)):
        for j in range(i + 1, len(sl)):
            W1, W2 = sl[i], sl[j]
            if len(W1 & W2) == 2 and not (W1 <= W2 or W2 <= W1) and (W1 | W2) == R1z:
                overlaps.append((W1, W2))
    if not covers and not overlaps:
        return False, f"NO COVER k={k} |R1|={len(R1)}", None
    nhigh = len(high)
    codim = lambda W: k - dim_of(len(W))
    outside = lambda W, e: 0 if e in W else 1
    problems = []
    handled = False
    branches = set()
    # rank identities and branch checks for every cover
    for cv in covers:
        if len(cv) <= 2:
            Ws = list(cv) + [frozenset((0,))] * (2 - len(cv))
            if any(rk[e] != outside(Ws[0], e) + outside(Ws[1], e) for e in V):
                problems.append("rank != H1+H2")
            handled = True  # prices <= 1, price-one tests exact
            branches.add('disjoint<=2')
        else:
            if any(F(rk[e]) != F(sum(outside(W, e) for W in cv) + (rk[e] == 2), 2) for e in V):
                problems.append("rank != (H1+H2+H3+A)/2")
            cs = tuple(sorted(codim(W) for W in cv))
            if cs[0] + cs[1] < k:
                problems.append(f"c1+c2 < k: {cs}")
            sP = sum(P(c) for c in cs)
            low_ok = all((P(cs[a]) + P(cs[b])) / 2 < 1 for a, b in ((0, 1), (0, 2), (1, 2)))
            if sP < 2 and low_ok:
                handled = True
                branches.add('disjoint3-price<1')
            else:
                exc = {4: {(1, 3, 3): 6, (2, 2, 2): 6, (2, 2, 3): 8}, 3: {(1, 2, 2): 2, (2, 2, 2): 4}}
                if k in exc and cs in exc[k]:
                    if exc[k][cs] != nhigh:
                        problems.append(f"exception {cs} at k={k} has {nhigh} high, post says {exc[k][cs]}")
                    branches.add(f'disjoint3-exception k={k} {cs}')
                elif k == 2 and nhigh == 0:
                    branches.add('k=2 three lines')
                    handled = True
                else:
                    problems.append(f"3-disjoint cover {cs} at k={k} not handled (sumP={float(sP)})")
    for W1, W2 in overlaps:
        if any(rk[e] != (1 if e else 0) + outside(W1, e) * outside(W2, e) for e in V):
            problems.append("rank != N + H1H2")
        cs = tuple(sorted((codim(W1), codim(W2))))
        if k == 3:
            if nhigh != 2:
                problems.append(f"k=3 overlap with {nhigh} high")
            branches.add('overlap k=3 (2 high)')
        elif cs[0] == 1:
            if k == 4:
                if 2 * nhigh > len(V):
                    problems.append("k=4 hyperplane overlap with density > 1/2")
                branches.add('overlap k=4 hyperplane (remaining counts)')
            else:
                if not PN(k) + P(cs[0]) + P(cs[1]) < 2:
                    problems.append(f"k>=5 hyperplane overlap price {cs}")
                branches.add('overlap k>=5 hyperplane')
                handled = True
        else:
            if k >= 5:
                if not PN(k) + P(cs[0]) + P(cs[1]) < 2:
                    problems.append(f"overlap price fails {cs} k={k}")
                handled = True
                branches.add('overlap k>=5')
            elif k == 4:
                if cs == (2, 2):
                    # split: W1 plus the two points of W2 outside W1
                    pts = sorted(W2 - W1)
                    split = (W1, frozenset((0, pts[0])), frozenset((0, pts[1])))
                    good = (len(pts) == 2 and all(rk[p] == 1 for p in pts)
                            and all(len(a & b) == 1 for a, b in itertools.combinations(split, 2))
                            and frozenset().union(*split) == R1z)
                    cs3 = tuple(sorted(codim(W) for W in split))
                    if not (good and cs3 == (2, 3, 3) and sum(P(c) for c in cs3) < 2):
                        problems.append("k=4 (2,2) split fails")
                    handled = True
                    branches.add('overlap k=4 (2,2) split -> (2,3,3)')
                else:
                    if not P(4) + P(cs[0]) + P(cs[1]) < 2:
                        problems.append(f"k=4 overlap {cs}")
                    handled = True
                    branches.add(f'overlap k=4 {cs}')
            else:
                problems.append(f"overlap at k={k}")
    # remaining-counts branch and the k=3 four-high branch
    if k == 3 and nhigh <= 2:
        handled = True
        branches.add('remaining k=3 (<=2 high)')
    if k == 4 and nhigh <= 8:
        handled = True
        branches.add('remaining k=4 (<=8 high)')
    if k == 3 and nhigh == 4:
        rest = frozenset(e for e in V if rk[e] < 2)
        if is_subspace(rest):
            branches.add('k=3 affine half')
            handled = True
        elif len(R1) == 3 and rank_indep(list(R1)):
            branches.add('k=3 three-plus-one (symmetric triple)')
            handled = True
        else:
            problems.append("k=3 four high: neither affine half nor three-plus-one")
    if not handled:
        problems.append(f"not handled: k={k} high={nhigh} covers={[len(c) for c in covers]} overlaps={len(overlaps)}")
    return not problems, problems, (k, tuple(sorted(branches)), len(covers) > 0, len(overlaps) > 0)


def rank_indep(vs):
    basis = []
    for v in vs:
        for b in basis:
            v = min(v, v ^ b)
        if v == 0:
            return False
        basis.append(v)
    return True


RK = {}


def init(n, m):
    global RK
    RK[(n, m)] = [rank_gf2(x, n, m) for x in range(1 << (n * m))]


def work(args):
    (n, m), bases = args
    rk = RK[(n, m)]
    out = []
    for basis in bases:
        el = span(basis)
        if max(rk[e] for e in el) > 2:
            continue
        ok, probs, info = analyze(el, rk)
        out.append((ok, probs, info))
    return out


def summarize(name, results):
    nfail = sum(1 for ok, _, _ in results if not ok)
    stats = {}
    for ok, probs, info in results:
        if info is None:
            continue
        key = (info[0], info[1])
        stats[key] = stats.get(key, 0) + 1
    lemma_fail = sum(1 for ok, probs, info in results if info is None)
    print(f"== {name}: {len(results)} spaces V, cover-lemma failures {lemma_fail}, case-analysis failures {nfail}")
    for ok, probs, info in results:
        if not ok:
            print("   FAIL:", probs, info)
            break
    for key in sorted(stats):
        print(f"   k={key[0]}: {stats[key]:7d}  branches {list(key[1])}")
    sys.stdout.flush()
    return nfail


def chunks(it, size):
    buf = []
    for x in it:
        buf.append(x)
        if len(buf) == size:
            yield buf
            buf = []
    if buf:
        yield buf


if __name__ == '__main__':
    total_fail = 0
    for (n, m) in [(2, 2), (2, 3), (2, 4)]:
        init(n, m)
        with Pool(12, initializer=init, initargs=(n, m)) as pool:
            res = []
            for part in pool.imap_unordered(work, (((n, m), c) for c in chunks(all_subspace_bases(n * m), 2000))):
                res.extend(part)
        total_fail += summarize(f"M_{n}x{m}, all subspaces", res)
    # M_3x3: BFS over subspaces with max rank <= 2
    n, m = 3, 3
    init(n, m)
    rk = RK[(n, m)]
    low = [x for x in range(1, 512) if rk[x] <= 2]
    seen = {1}  # element sets as bitmasks; {0}
    level = [(0,)]
    allV = [[0]]
    while level:
        nxt = []
        for el in level:
            S = set(el)
            for x in low:
                if x in S:
                    continue
                new = [e ^ x for e in el]
                if any(rk[e] > 2 for e in new):
                    continue
                key = 0
                for e in el:
                    key |= 1 << e
                for e in new:
                    key |= 1 << e
                if key in seen:
                    continue
                seen.add(key)
                nxt.append(tuple(sorted(el + tuple(new))))
        level = nxt
        allV.extend(list(v) for v in nxt)
    print(f"M_3x3 max-rank<=2 subspaces: {len(allV)} (BFS)")
    bases_like = allV
    res = []
    for el in bases_like:
        ok, probs, info = analyze(el, rk)
        res.append((ok, probs, info))
    total_fail += summarize("M_3x3, all subspaces with max rank <= 2", res)
    print()
    print("TOTAL case-analysis failures:", total_fail)
