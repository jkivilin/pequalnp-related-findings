#!/usr/bin/env python3
"""Side project 248, items (9)-(12): pjscruggs 20354785 (uniform upper-triangular m x m, m <= 8).
- literal reduction to a partial permutation, brute force over all matrices for m <= 5;
- the column-by-column (Markov) distribution of partial permutations for m <= 8 (exact integers);
- the flag-degree histograms, surviving counts, nested-check prices (exact integer comparisons);
- the switch inequalities (rigorous rational intervals for 2^x);
- m = 3, 4: ANF degree of every flag [(U M V)_{IxJ} = 0] <= #pairs i <= j;
- m = 3, 4, 5: the double cosets B M B equal the partial-permutation classes, and the true least
  firing-flag bound over the whole coset versus the procedure's bound.
Self-contained.  Exact arithmetic for every inequality."""
import itertools
import math
import sys
from fractions import Fraction as Fr

import numpy as np

FAIL = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


# ---------- rigorous 2^x ----------
P = 300


def rdn(x):
    return Fr((x.numerator << P) // x.denominator, 1 << P)


def rup(x):
    return Fr(-((-x.numerator << P) // x.denominator), 1 << P)


def _ln2():
    K = 160
    s = sum(Fr(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(K))
    return 2 * s, 2 * (s + Fr(9, 8 * (2 * K + 1) * 3 ** (2 * K + 1)))


LN2 = _ln2()


def exp_iv(y):
    k = 0
    while abs(y) / (1 << k) > Fr(1, 2):
        k += 1
    z = y / (1 << k)
    N = 50
    s, t = Fr(0), Fr(1)
    for n in range(N):
        s += t
        t = t * z / (n + 1)
    R = 2 * abs(z) ** N / math.factorial(N)
    lo, hi = rdn(s - R), rup(s + R)
    for _ in range(k):
        lo, hi = rdn(lo * lo), rup(hi * hi)
    return lo, hi


def pow2_iv(x):
    x = Fr(x)
    if x >= 0:
        return exp_iv(x * LN2[0])[0], exp_iv(x * LN2[1])[1]
    return exp_iv(x * LN2[1])[0], exp_iv(x * LN2[0])[1]


# ---------- matrices: bit index of position (i, j), i <= j ----------
def positions(m):
    return [(i, j) for j in range(m) for i in range(j + 1)]   # column-major


def to_rows(x, m):
    rows = [0] * m
    for k, (i, j) in enumerate(positions(m)):
        if x >> k & 1:
            rows[i] |= 1 << j
    return rows


def reduce_literal(rows, m):
    """The post's procedure with literal elementary operations.  rows[i] bit j = entry (i, j).
    Returns pivot tuple piv[j] (row or -1) and checks the final matrix is that partial permutation."""
    rows = list(rows)
    piv = []
    occ = {}  # pivot row -> column
    for j in range(m):
        # clear used pivot rows with earlier columns: col j += col c (c < j), c the pivot column of row r
        for r, c in occ.items():
            if rows[r] >> j & 1:
                for t in range(m):
                    if rows[t] >> c & 1:
                        rows[t] ^= 1 << j
        cand = [i for i in range(j + 1) if i not in occ and rows[i] >> j & 1]
        if not cand:
            piv.append(-1)
            continue
        p = max(cand)                         # bottommost remaining
        for i in range(p):                    # clear above it with its row (row i += row p, i < p)
            if rows[i] >> j & 1:
                rows[i] ^= rows[p]
        occ[p] = j
        piv.append(p)
    # every entry below the diagonal stays zero (operations are upper unitriangular)
    assert all((rows[i] & ((1 << i) - 1)) == 0 for i in range(m))
    target = [0] * m
    for j, p in enumerate(piv):
        if p >= 0:
            target[p] |= 1 << j
    assert rows == target, (rows, target)
    return tuple(piv)


def markov(m):
    """exact counts (out of 2^(m(m+1)/2)) of each partial permutation, column by column:
    the unoccupied entries of column j are uniform; pivot = bottommost unoccupied 1."""
    out = {}

    def rec(j, piv, occ, cnt):
        if j == m:
            out[tuple(piv)] = cnt
            return
        un = [i for i in range(j + 1) if i not in occ]          # unoccupied rows <= j
        no = len(occ)
        u = len(un)
        for k, r in enumerate(reversed(un), start=1):            # k-th from the bottom
            rec(j + 1, piv + [r], occ | {r}, cnt * (2 ** no) * 2 ** (u - k))
        rec(j + 1, piv + [-1], occ, cnt * 2 ** no)

    rec(0, [], frozenset(), 1)
    return out


def delta_all(piv, m):
    """the post's failure-degree bound for each s = 1..m (threshold rank >= m-s+1); inf if impossible."""
    best = [math.inf] * (m + 1)
    for Imask in range(1, 1 << m):
        nI = bin(Imask).count("1")
        cum = [0]
        for j in range(m):
            if piv[j] >= 0 and Imask >> piv[j] & 1:
                continue                      # column with a pivot in I: excluded from J
            cum.append(cum[-1] + bin(Imask & ((2 << j) - 1)).count("1"))   # #{i in I: i <= j}
        for s in range(1, m + 1):
            k = m + s - nI
            if 0 <= k < len(cum) and cum[k] < best[s]:
                best[s] = cum[k]
    return best


def rank_of(piv):
    return sum(1 for p in piv if p >= 0)


claims = {
    3: ([137, 1550, 3000], [8, 29, 72]),
    4: ([15, 463, 2794, 4000], [1, 12, 28, 64]),
    5: ([1, 62, 991, 4000, 5000], [1, 2, 12, 28, 57]),
    6: ([1, 4, 159, 1714, 5000, 6000], [1, 1, 2, 11, 27, 52]),
    7: ([1, 1, 11, 323, 2617, 6000, 7000], [1, 1, 1, 3, 11, 27, 48]),
    8: ([1, 1, 1, 26, 562, 3684, 7000, 8000], [1, 1, 1, 1, 3, 11, 26, 45]),
}
m4_hist_claim = [{10: 1}, {6: 30, 7: 20}, {3: 312, 4: 96, 5: 32}, {1: 960}]
m4_surv_claim = [1023, 974, 584, 64]

results = {}
for m in range(3, 9):
    N = 2 ** (m * (m + 1) // 2)
    mk = markov(m)
    check(sum(mk.values()) == N, f"m={m}: Markov counts sum to 2^{m*(m+1)//2}; {len(mk)} partial permutations")
    if m <= 5:
        bf = {}
        for x in range(N):
            pv = reduce_literal(to_rows(x, m), m)
            bf[pv] = bf.get(pv, 0) + 1
        check(bf == mk, f"m={m}: literal brute force over all {N} matrices reproduces the Markov counts exactly")
    # rank distribution and q_i
    rk = [0] * (m + 1)
    for pv, c in mk.items():
        rk[rank_of(pv)] += c
    q = [None] + [Fr(sum(rk[i:]), N) for i in range(1, m + 1)]
    mu = sum(q[1:])
    # histograms per threshold i = rank >= i  (s = m - i + 1)
    hists, surv, prices_exact, udata = [], [], [], []
    dl = {pv: delta_all(pv, m) for pv in mk}
    for i in range(1, m + 1):
        s = m - i + 1
        h = {}
        for pv, c in mk.items():
            d = dl[pv][s]
            finite = d < math.inf
            check_ok = finite == (rank_of(pv) <= m - s)
            if not check_ok:
                FAIL.append(f"m={m} finiteness mismatch {pv} s={s}")
            if finite:
                h[d] = h.get(d, 0) + c
        hists.append(dict(sorted(h.items())))
        D = max(h)
        u = [N - sum(c for d, c in h.items() if d <= hh) for hh in range(D + 1)]
        surv.append(u[D])
        udata.append(u)
        prices_exact.append(sum(math.log2(u[hh] / u[D]) for hh in range(D)))
    results[m] = dict(q=q, mu=mu, hists=hists, surv=surv, u=udata, price=prices_exact, mk=mk, dl=dl, N=N)
    print(f"m={m}: rank counts {rk}, mu = {float(mu):.6f}")
    for i in range(1, m + 1):
        print(f"   rank>={i}: |T| = {surv[i-1]}, hist {hists[i-1]}, lemma price {prices_exact[i-1]:.6f}")

check(results[4]["hists"] == m4_hist_claim, "m=4 histograms {10:1},{6:30,7:20},{3:312,4:96,5:32},{1:960}")
check(results[4]["surv"] == m4_surv_claim, "m=4 surviving counts 1023, 974, 584, 64 of 1024")


# ---------- prices: exact comparison with the table ----------
def lemma_lt(u, c):        # sum_{h<D} log2(u_h/u_D) < c  (c Fraction)
    D = len(u) - 1
    num = 1
    for hh in range(D):
        num *= u[hh]
    return num ** c.denominator < 2 ** c.numerator * u[D] ** (D * c.denominator)


for m in range(3, 9):
    pr, sw = claims[m]
    rows = []
    ok = True
    for i in range(1, m + 1):
        c = Fr(pr[i - 1], 1000)
        u = results[m]["u"][i - 1]
        minors = m - (m - i + 1) + 1          # exact cover from random combinations of i x i minors: degree i
        assert minors == i
        via_lemma = lemma_lt(u, c)
        via_minors = c >= i
        tight = not lemma_lt(u, c - Fr(1, 1000))
        rows.append((i, pr[i - 1], f"{results[m]['price'][i-1]:.4f}", "lemma" if via_lemma else ("minors" if via_minors else "NONE"),
                     "tight" if (tight or not via_lemma) else "loose"))
        ok &= via_lemma or via_minors
    check(ok, f"m={m}: every table price is valid (strictly above the nested-check value, or >= i via minors)")
    print("   ", rows)

# ---------- switch inequalities ----------
def fj(qs, cs, j, lam):
    """rigorous interval of j 2^-lam + sum_{i>j} q_i 2^((c_i-1) lam)."""
    lo, hi = pow2_iv(-lam)
    LO, HI = j * lo, j * hi
    for i in range(j + 1, len(qs)):
        a, b = pow2_iv((cs[i] - 1) * lam)
        LO += qs[i] * a
        HI += qs[i] * b
    return LO, HI


thin = []
for m in range(3, 9):
    pr, sw = claims[m]
    qs = results[m]["q"]
    mu = results[m]["mu"]
    cs = [None] + [Fr(p, 1000) for p in pr]
    lams = [Fr(0)] + [Fr(s, 100) for s in sw]
    ok = True
    worst = Fr(0)
    for j in range(0, m + 1):
        ends = [lams[j]] + ([lams[j + 1]] if j < m else [])
        for lam in ends:
            LO, HI = fj(qs, cs, j, lam)
            if lam == 0 and j == 0:
                ok &= HI >= mu >= LO
                continue
            ok &= HI < mu
            worst = max(worst, HI / mu)
            thin.append((float(1 - HI / mu), m, j, float(lam)))
    # all-constant tail: m 2^-lam decreasing, checked at lams[m] above
    check(ok, f"m={m}: switch inequalities hold at all interval endpoints (max f_j/mu = {float(worst):.6f})")
thin.sort()
print("thinnest margins 1 - f_j/mu (m, j, lambda):", [(f"{a:.2e}", b, c, d) for a, b, c, d in thin[:6]])

# (mine) the m = 3 case with thresholds only, and where each f_j actually stays below mu (float scan)
for m in range(3, 9):
    pr, sw = claims[m]
    qs = [float(x) if x is not None else None for x in results[m]["q"]]
    mu = float(results[m]["mu"])
    cs = [None] + [p / 1000 for p in pr]
    f = lambda j, l: j * 2 ** -l + sum(qs[i] * 2 ** ((cs[i] - 1) * l) for i in range(j + 1, m + 1))
    best = []
    for l in [k / 10000 for k in range(1, 20001)]:
        best.append(min(f(j, l) for j in range(m + 1)) / mu)
    print(f"   float m={m}: max over lambda in (0,2] of min_j f_j/mu = {max(best):.6f} "
          f"(thresholds+constants, any switch points)")

# ---------- flags: ANF degree for m = 3, 4 ----------
def unitri(m):
    free = [(i, j) for i in range(m) for j in range(i + 1, m)]
    for bits in range(1 << len(free)):
        U = np.eye(m, dtype=np.int64)
        for k, (i, j) in enumerate(free):
            if bits >> k & 1:
                U[i, j] = 1
        yield U


def all_mats(m):
    pos = positions(m)
    n = len(pos)
    Ms = np.zeros((1 << n, m, m), dtype=np.int64)
    xs = np.arange(1 << n)
    for k, (i, j) in enumerate(pos):
        Ms[:, i, j] = (xs >> k) & 1
    return Ms


def mobius_deg(T, nbits):
    """T: (F, 2^nbits) uint8 truth tables -> ANF degree of each row."""
    T = T.copy()
    for b in range(nbits):
        step = 1 << b
        T = T.reshape(T.shape[0], -1, 2, step)
        T[:, :, 1, :] ^= T[:, :, 0, :]
        T = T.reshape(T.shape[0], -1)
    pc = np.array([bin(x).count("1") for x in range(1 << nbits)])
    return np.where(T.any(axis=1), (T * pc).max(axis=1), -1)


for m in (3, 4):
    Ms = all_mats(m)
    nb = m * (m + 1) // 2
    IJ = []
    for s in range(1, m + 1):
        for I in itertools.chain.from_iterable(itertools.combinations(range(m), k) for k in range(m + 1)):
            for J in itertools.combinations(range(m), m + s - len(I)) if 0 <= m + s - len(I) <= m else []:
                pairs = sum(1 for i in I for j in J if i <= j)
                IJ.append((s, I, J, pairs))
    bound = np.array([p for *_, p in IJ])
    worst_gap, nflags, maxdeg = None, 0, 0
    ok = True
    for U in unitri(m):
        for V in unitri(m):
            Nm = np.einsum("ab,xbc,cd->xad", U, Ms, V) % 2
            T = np.zeros((len(IJ), 1 << nb), dtype=np.uint8)
            for k, (s, I, J, _) in enumerate(IJ):
                T[k] = (Nm[:, list(I)][:, :, list(J)].reshape(1 << nb, -1).sum(axis=1) == 0)
            dg = mobius_deg(T, nb)
            ok &= bool(np.all(dg <= bound))
            nflags += len(IJ)
    check(ok, f"m={m}: ANF degree of every flag [(UMV)_IxJ = 0] <= #(i<=j pairs): {nflags} flags "
              f"({len(IJ)} (I,J) x {nflags // len(IJ)} (U,V))")

# ---------- double cosets and the true least firing-flag bound, m = 3, 4, 5 ----------
for m in (3, 4, 5):
    pos = positions(m)
    nb = len(pos)
    NN = 1 << nb
    # orbit of the (U,V) action via generators (row i += row j, i<j; col j += col i, i<j)
    def code(rows):
        x = 0
        for k, (i, j) in enumerate(pos):
            if rows[i] >> j & 1:
                x |= 1 << k
        return x

    def rowop(x, i, j):              # row i += row j, i < j
        rows = to_rows(x, m)
        rows[i] ^= rows[j]
        return code(rows)

    def colop(x, i, j):              # col j += col i, i < j
        return code([r ^ ((r >> i & 1) << j) for r in to_rows(x, m)])

    gens = []
    for i in range(m):
        for j in range(i + 1, m):
            gens.append([rowop(x, i, j) for x in range(NN)])
            gens.append([colop(x, i, j) for x in range(NN)])
    parent = list(range(NN))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for g in gens:
        for x in range(NN):
            ra, rb = find(x), find(g[x])
            if ra != rb:
                parent[ra] = rb
    cls = [reduce_literal(to_rows(x, m), m) for x in range(NN)]
    orb = {}
    for x in range(NN):
        orb.setdefault(find(x), set()).add(cls[x])
    check(all(len(v) == 1 for v in orb.values()) and len(orb) == len(results[m]["mk"]),
          f"m={m}: the B x B orbits are exactly the {len(orb)} partial-permutation classes")
    # true least bound: min over coset elements N and zero blocks I x J of #pairs
    masks = []
    for s in range(1, m + 1):
        for k in range(s, m + 1):
            for I in itertools.combinations(range(m), k):
                for J in itertools.combinations(range(m), m + s - k):
                    bm = 0
                    for t, (i, j) in enumerate(pos):
                        if i in I and j in J:
                            bm |= 1 << t
                    masks.append((s, bm, bin(bm).count("1")))
    xs = np.arange(NN)
    z = {s: np.full(NN, 10 ** 6) for s in range(1, m + 1)}
    for s, bm, pc in masks:
        hit = (xs & bm) == 0
        z[s] = np.where(hit, np.minimum(z[s], pc), z[s])
    diffs = 0
    better = {}
    for s in range(1, m + 1):
        best = {}
        for x in range(NN):
            best[cls[x]] = min(best.get(cls[x], 10 ** 6), int(z[s][x]))
        for pv, v in best.items():
            d = results[m]["dl"][pv][s]
            dd = d if d < math.inf else 10 ** 6
            if v != dd:
                diffs += 1
                better[(s, pv)] = (v, d)
            if v > dd:
                FAIL.append(f"m={m}: true bound above procedure bound?? {pv} s={s}")
    check(all(v[0] <= v[1] for v in better.values()), f"m={m}: true coset minimum <= procedure bound everywhere")
    print(f"   m={m}: classes x thresholds where the whole-coset minimum beats the procedure: {diffs}")
    if diffs:
        # recompute prices with the whole-coset minima (mine)
        for i in range(1, m + 1):
            s = m - i + 1
            h = {}
            for pv, c in results[m]["mk"].items():
                d = results[m]["dl"][pv][s]
                if (s, pv) in better:
                    d = better[(s, pv)][0]
                if d < math.inf and d < 10 ** 6:
                    h[d] = h.get(d, 0) + c
            D = max(h)
            u = [results[m]["N"] - sum(c for d, c in h.items() if d <= hh) for hh in range(D + 1)]
            pr = sum(math.log2(u[hh] / u[D]) for hh in range(D))
            print(f"      rank>={i}: coset-min hist {dict(sorted(h.items()))}, price {pr:.6f} "
                  f"(procedure {results[m]['price'][i-1]:.6f})")

print("ALL PASS" if not FAIL else f"{len(FAIL)} FAILURES: {FAIL[:10]}")
