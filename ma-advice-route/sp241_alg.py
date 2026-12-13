#!/usr/bin/env python3
"""Side project 241, item (5): exact test of the 20352965 moment algorithm.

Terms: random invertible affine coordinates z = Mx + b, u = z[:h], v = z[h:],
T(z) = sum_{|J|<=D} A_J(v) u^J with random integer tables, D = floor(p*h).
Checked against brute force, all in exact integer arithmetic:
  A. global Walsh list: per-fiber weighted upper zeta, WHT across v per local
     mask, transpose change of basis and translation signs;
  B. term-term moments by sorted merge of global lists (different bases);
  C. input-parity moments by lookup;
  D. term-correction moments by the block algorithm (blocks of size s/4..s/2
     inside u, each mask to a block with relative weight <= p, WHT over all
     other coordinates per local mask, sum over local masks at the points);
  E. correction lists merged per function, point-point by intersection;
  F. a toy quadratic verifier cost assembled from the moments.
"""
import sys
import math
import random
from fractions import Fraction
import numpy as np

PC = np.bitwise_count


def gf2_rank(rows, n):
    rows = list(rows)
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, len(rows)):
            if rows[i] >> col & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> col & 1:
                rows[i] ^= rows[r]
        r += 1
    return r


def gf2_inv(rows, n):
    a = list(rows)
    inv = [1 << i for i in range(n)]
    for col in range(n):
        piv = next(i for i in range(col, n) if a[i] >> col & 1)
        a[col], a[piv] = a[piv], a[col]
        inv[col], inv[piv] = inv[piv], inv[col]
        for i in range(n):
            if i != col and a[i] >> col & 1:
                a[i] ^= a[col]
                inv[i] ^= inv[col]
    return inv


def transpose(rows, n):
    return [sum(((rows[i] >> j) & 1) << i for i in range(n)) for j in range(n)]


def rand_invertible(n, rng):
    while True:
        rows = [rng.getrandbits(n) for _ in range(n)]
        if gf2_rank(rows, n) == n:
            return rows


def apply_lin(rows, xs):
    z = np.zeros_like(xs)
    for i, rm in enumerate(rows):
        z |= ((PC(xs & rm) & 1).astype(np.int64)) << i
    return z


def wht(a):
    a = a.copy()
    N = a.shape[0]
    rest = a.shape[1:]
    h = 1
    while h < N:
        a = a.reshape((-1, 2, h) + rest)
        x = a[:, 0].copy()
        y = a[:, 1].copy()
        a[:, 0] = x + y
        a[:, 1] = x - y
        h *= 2
    return a.reshape((N,) + rest)


def zeta(g, h, upper):
    """Subset (lower) or superset (upper) sums along the last axis (2^h)."""
    V = g.shape[0]
    for i in range(h):
        g = g.reshape(V, -1, 2, 1 << i)
        if upper:
            g[:, :, 0, :] += g[:, :, 1, :]
        else:
            g[:, :, 1, :] += g[:, :, 0, :]
    return g.reshape(V, 1 << h)


class Term:
    def __init__(self, n, h, p, rng, nrng, amp=20, density=0.6):
        self.n, self.h = n, h
        self.D = int(Fraction(p) * h)  # floor(p h)
        self.M = rand_invertible(n, rng)
        self.b = rng.getrandbits(n)
        self.MT = transpose(self.M, n)
        self.MinvT = transpose(gf2_inv(self.M, n), n)
        V = 1 << (n - h)
        wt = PC(np.arange(1 << h))
        A = nrng.integers(-amp, amp + 1, size=(V, 1 << h)).astype(np.int64)
        A *= (nrng.random(size=A.shape) < density)
        A[:, wt > self.D] = 0
        self.A = A

    def truth_z(self):
        T = zeta(self.A.copy(), self.h, upper=False)  # T(u,v)=sum_{J<=u} A_J(v)
        return T.reshape(-1)  # index z = v*2^h + u

    def global_list(self):
        n, h, D = self.n, self.h, self.D
        wt = PC(np.arange(1 << h)).astype(np.int64)
        g = self.A * (np.int64(1) << np.maximum(D - wt, 0))
        g[:, wt > D] = 0
        g = zeta(g, h, upper=True)
        cK = g * np.where(wt % 2 == 1, -1, 1)  # 2^D * fiber Walsh coefficients
        assert not cK[:, wt > D].any()
        C = wht(cK)  # transform across v, per local mask
        Ws, Ks = np.nonzero(C)
        m = (Ws.astype(np.int64) << h) | Ks.astype(np.int64)
        w = apply_lin(self.MT, m)
        sign = np.where(PC(m & self.b) & 1, -1, 1)
        vals = C[Ws, Ks] * sign
        order = np.argsort(w)
        self.nlocal = int((np.abs(cK).sum(axis=0) != 0).sum())
        self.scale = D + n - h  # T_hat(w) = 2^-scale * G[w]
        return w[order], vals[order]


def merge_dot(l1, l2):
    w1, v1 = l1
    w2, v2 = l2
    i = j = 0
    s = 0
    while i < len(w1) and j < len(w2):
        if w1[i] < w2[j]:
            i += 1
        elif w1[i] > w2[j]:
            j += 1
        else:
            s += int(v1[i]) * int(v2[j])
            i += 1
            j += 1
    return s


def blocks_for(h, s):
    lo, hi = max(1, s // 4), max(1, s // 2)
    nb = -(-h // hi)
    sizes = [h // nb + (1 if i < h % nb else 0) for i in range(nb)]
    assert all(lo <= z <= hi for z in sizes), (h, s, sizes)
    out, pos = [], 0
    for z in sizes:
        out.append(sum(1 << k for k in range(pos, pos + z)))
        pos += z
    return out


def submasks(m):
    s = m
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & m


def mixed_block(term, glist, pts, vals, p, s, stats):
    """2^scale * sum_x e_x T(x) via the block algorithm, from the global list."""
    n, h = term.n, term.h
    w, G = glist
    m = apply_lin(term.MinvT, w)  # back to the term's coordinates
    sign = np.where(PC(m & term.b) & 1, -1, 1)
    C = G * sign
    K = m & ((1 << h) - 1)
    assert PC(K).max(initial=0) <= term.D  # support check (dual projection)
    z = apply_lin(term.M, pts) ^ term.b
    blocks = blocks_for(h, s)
    pf = Fraction(p)
    uniqK = np.unique(K)
    assign = {}
    for k in uniqK.tolist():
        for bi, Bm in enumerate(blocks):
            if pf.denominator * bin(k & Bm).count("1") <= pf.numerator * bin(Bm).count("1"):
                assign[k] = bi
                break
        else:
            raise AssertionError("no admissible block")
    stats["masks"] += len(uniqK)
    kb = np.array([assign[k] for k in K.tolist()]) if len(K) else np.array([], dtype=np.int64)
    total = 0
    for bi, Bm in enumerate(blocks):
        bsz = bin(Bm).count("1")
        sel_b = kb == bi
        for kap in submasks(Bm):
            if pf.denominator * bin(kap).count("1") > pf.numerator * bsz:
                continue
            stats["local"] += 1
            sel = sel_b & ((K & Bm) == kap)
            if not sel.any():
                continue
            arr = np.zeros(1 << n, dtype=np.int64)
            np.add.at(arr, m[sel] & ~np.int64(Bm), C[sel])
            g = wht(arr)
            chi = np.where(PC(z & kap) & 1, -1, 1)
            total += sum(int(e) * int(c) * int(gv) for e, c, gv in zip(vals, chi, g[z]))
    return total


def merge_corrections(raw):
    pts = np.concatenate([r[0] for r in raw])
    vals = np.concatenate([r[1] for r in raw])
    order = np.argsort(pts, kind="stable")
    pts, vals = pts[order], vals[order]
    up, idx = np.unique(pts, return_index=True)
    sums = np.add.reduceat(vals, idx)
    keep = sums != 0
    return up[keep], sums[keep]


def run_case(n, p, s, nterms, rng, nrng, log):
    N = 1 << n
    xs = np.arange(N, dtype=np.int64)
    funcs = []
    for f in range(2):
        terms = []
        for _ in range(nterms):
            h = rng.randint(max(s, 2), n)
            t = Term(n, h, p, rng, nrng)
            tz = t.truth_z()
            t.tx = tz[apply_lin(t.M, xs) ^ t.b]
            t.gl = t.global_list()
            # A: global list equals brute-force Walsh transform
            Wx = wht(t.tx.copy())
            dense = np.zeros(N, dtype=object)
            dense[t.gl[0]] = t.gl[1].astype(object)
            ok = all(int(Wx[i]) << t.scale == int(dense[i]) << n for i in range(N))
            assert ok, "global list mismatch"
            bound = sum(math.comb(h, i) for i in range(t.D + 1)) << (n - h)
            assert len(t.gl[0]) <= bound and t.nlocal <= bound >> (n - h)
            terms.append(t)
        Mc = N >> s
        raw = []
        for _ in range(3):  # duplicates across raw lists
            P = nrng.integers(0, N, size=Mc // 2)
            raw.append((P.astype(np.int64), nrng.integers(-9, 10, size=len(P)).astype(np.int64)))
        cp, cv = merge_corrections(raw)
        dense_c = np.zeros(N, dtype=np.int64)
        for P, Vv in raw:
            np.add.at(dense_c, P, Vv)
        assert np.array_equal(np.nonzero(dense_c)[0], cp) and np.array_equal(dense_c[cp], cv)
        funcs.append((terms, cp, cv, dense_c))
    stats = {"masks": 0, "local": 0}
    checks = 0
    two = lambda k: Fraction(1, 1 << k)
    # moments E[f_i f_j], E[f_i], E[chi_S f_i]
    Smask = rng.getrandbits(n) | 1
    def mom(fi, fj):
        nonlocal checks
        ti, ci, vi, di = funcs[fi]
        tj, cj, vj, dj = funcs[fj]
        tot = Fraction(0)
        for a in ti:
            for bt in tj:
                val = merge_dot(a.gl, bt.gl)
                brute = int(np.dot(a.tx.astype(object), bt.tx.astype(object)))
                assert Fraction(val) * two(a.scale + bt.scale) == Fraction(brute, N)
                checks += 1
                tot += Fraction(brute, N)
        for a, (cp, cv) in [(a, (cj, vj)) for a in ti] + [(bt, (ci, vi)) for bt in tj]:
            val = mixed_block(a, a.gl, cp, cv, p, s, stats)
            brute = int(np.dot(a.tx[cp].astype(object), cv.astype(object)))
            assert val == brute << a.scale, "mixed moment mismatch"
            checks += 1
            tot += Fraction(brute, N)
        common, ia, ib = np.intersect1d(ci, cj, return_indices=True)
        pp = int(np.dot(vi[ia].astype(object), vj[ib].astype(object)))
        assert pp == int(np.dot(di.astype(object), dj.astype(object)))
        checks += 1
        return tot + Fraction(pp, N)
    def lin(fi, mask):
        nonlocal checks
        ti, ci, vi, di = funcs[fi]
        tot = Fraction(0)
        chi_c = np.where(PC(ci & mask) & 1, -1, 1)
        tot += Fraction(int(np.dot(chi_c.astype(object), vi.astype(object))), N)
        for a in ti:
            k = np.searchsorted(a.gl[0], mask)
            g = int(a.gl[1][k]) if k < len(a.gl[0]) and a.gl[0][k] == mask else 0
            tot += Fraction(g) * two(a.scale)
        checks += 1
        return tot
    full = [sum(t.tx for t in funcs[i][0]) + funcs[i][3] for i in range(2)]
    chiS = np.where(PC(xs & Smask) & 1, -1, 1)
    tbit = (1 - chiS) // 2
    for i in range(2):
        for j in range(2):
            m_ij = mom(i, j)
            assert m_ij == Fraction(int(np.dot(full[i].astype(object), full[j].astype(object))), N)
        assert lin(i, 0) == Fraction(int(full[i].sum()), N)
        assert lin(i, Smask) == Fraction(int(np.dot(chiS, full[i])), N)
    # F: toy verifier cost E[y1(y1-1) + (y1+y2-1)^2 + (t-y1)^2] from moments
    E11, E22, E12 = mom(0, 0), mom(1, 1), mom(0, 1)
    E1, E2 = lin(0, 0), lin(1, 0)
    Et1 = (E1 - lin(0, Smask)) / 2
    cost = (E11 - E1) + (E11 + E22 + 2 * E12 - 2 * E1 - 2 * E2 + 1) + (Fraction(1, 2) - 2 * Et1 + E11)
    y1, y2 = full
    brute = Fraction(int((y1 * (y1 - 1) + (y1 + y2 - 1) ** 2 + (tbit - y1) ** 2).sum()), N)
    assert cost == brute
    log(f"n={n:2d} p={p} s={s} terms/f={nterms} h={[t.h for f in funcs for t in f[0]]} "
        f"corr={[len(f[1]) for f in funcs]} checks={checks} masks={stats['masks']} "
        f"local-mask-transforms={stats['local']} cost={float(cost):.3f} OK")
    return checks


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 241
    rng = random.Random(seed)
    nrng = np.random.default_rng(seed)
    out = []
    log = lambda s: (print(s, flush=True), out.append(s))
    total = 0
    cases = [(10, "1/4", 8), (10, "1/3", 6), (12, "2/5", 8), (12, "1/3", 10),
             (14, "1/4", 8), (14, "2/5", 12), (13, "1/3", 8), (11, "3/7", 7)]
    for (n, p, s) in cases:
        for rep in range(2):
            total += run_case(n, Fraction(p), s, 3, rng, nrng, log)
    log(f"ALL PASS: {len(cases) * 2} cases, {total} moment checks against brute force")


if __name__ == "__main__":
    main()
