#!/usr/bin/env python3
"""Side project 247, item (6) continued, symmetric 2x2 GF(2) ensemble (see a_lp_n12.py).

Part 1: exact rational C_2 (dual y with denominator 21, primal rationalised), and the best
        product weight at n=2 with w(000)=0 (scan of the S3-symmetric family + Nelder-Mead).
Part 2: certified UPPER bound on C_3 by column generation over degree-<=3 supports in 9 bits,
        with heuristic (local-search) separation.  No lower bound on C_3 beyond 1.
"""
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog, minimize

T0 = time.time()
RANK = [0, 1, 1, 2, 1, 2, 2, 2]
RS = 11


def log(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, flush=True)


def monomials(N, deg):
    pts = np.arange(1 << N)
    ms = [m for m in range(1 << N) if bin(m).count("1") <= deg]
    return ms, np.array([(pts & m) == m for m in ms], dtype=bool)


def pmass(n):
    num = np.ones(8 ** n, dtype=np.int64)
    for p in range(8 ** n):
        q = p
        for _ in range(n):
            num[p] *= RANK[q & 7]
            q >>= 3
    return num


def anf_degree(tt):
    """Moebius transform of a 0/1 truth table; returns max monomial degree with coefficient 1."""
    f = tt.astype(np.uint8).copy()
    N = int(np.log2(len(f)))
    for i in range(N):
        step = 1 << i
        f = f.reshape(-1, 2 * step)
        f[:, step:] ^= f[:, :step]
        f = f.reshape(-1)
    idx = np.nonzero(f)[0]
    return max(bin(int(i)).count("1") for i in idx) if len(idx) else -1


def solve_lp(cols, P):
    A = np.stack(cols, axis=1).astype(np.float64)
    A = A / A.sum(axis=0, keepdims=True)
    res = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-P, bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    return res.fun, res.x, -res.ineqlin.marginals


def exact_ub(cols, a, pnum, pden, limit=None):
    npts = len(pnum)
    V = [Fraction(0)] * npts
    tot = Fraction(0)
    for c, ai in zip(cols, a):
        if ai <= 0:
            continue
        fa = Fraction(float(ai))
        if limit:
            fa = fa.limit_denominator(limit)
        tot += fa
        pts = np.nonzero(c)[0]
        share = fa / len(pts)
        for p in pts:
            V[p] += share
    lam = Fraction(0)
    for p in range(npts):
        if pnum[p]:
            lam = max(lam, Fraction(int(pnum[p]), pden) / V[p])
    return lam * tot, lam, tot


def all_rm26():
    ms, M = monomials(6, 2)
    w = (M.astype(np.uint64) << np.arange(64, dtype=np.uint64)).sum(axis=1, dtype=np.uint64)
    arr = np.zeros(1, dtype=np.uint64)
    for g in w:
        arr = np.concatenate([arr, arr ^ g])
    return arr[1:]


POP8 = np.array([bin(i).count("1") for i in range(256)], dtype=np.int64)


_BIDX = {}


def set_sums(tts, vals, dtype):
    key = id(tts)
    if key not in _BIDX:
        _BIDX[key] = (tts, [((tts >> np.uint64(8 * j)) & np.uint64(255)).astype(np.uint8)
                            for j in range(8)])
    bidx = _BIDX[key][1]
    s = np.zeros(len(tts), dtype=dtype)
    for j in range(8):
        t = np.zeros(256, dtype=dtype)
        for k in range(8):
            t[((np.arange(256) >> k) & 1) == 1] += vals[8 * j + k]
        s += t[bidx[j]]
    return s


def tt_bits(tt, npts):
    return np.array([(int(tt) >> p) & 1 for p in range(npts)], dtype=bool)


def main():
    # ---------------- Part 1: n = 2 exactly ----------------
    tts2 = all_rm26()
    cnt2 = np.zeros(len(tts2), dtype=np.int64)
    for j in range(8):
        cnt2 += POP8[((tts2 >> np.uint64(8 * j)) & np.uint64(255)).astype(np.int64)]
    pnum1, pnum2 = pmass(1), pmass(2)
    P2 = pnum2 / RS ** 2
    _, M1 = monomials(3, 1)
    c1 = []
    for coef in range(1, 16):
        tt = np.zeros(8, dtype=bool)
        for i in range(4):
            if coef >> i & 1:
                tt ^= M1[i]
        if tt.any():
            c1.append(tt)
    cols2 = [np.outer(b, a).reshape(-1) for a in c1 for b in c1]  # p = l0 + 8 l1
    seen = set(np.packbits(c, bitorder="little").tobytes() for c in cols2)
    while True:
        obj, a2, y2 = solve_lp(cols2, P2)
        means = set_sums(tts2, y2, np.float64) / cnt2
        if means.max() <= 1 + 1e-10:
            break
        for i in np.argsort(-means)[:400]:
            if means[i] <= 1 + 1e-10:
                break
            c = tt_bits(tts2[i], 64)
            key = np.packbits(c, bitorder="little").tobytes()
            if key not in seen:
                seen.add(key)
                cols2.append(c)
    # exact dual: symmetrise over S3 wr S2, scale by 21, round, verify integrality and feasibility
    import itertools
    perms = []
    for bp in itertools.permutations(range(2)):
        for ps in itertools.product(list(itertools.permutations(range(3))), repeat=2):
            m = np.zeros(64, dtype=np.int64)
            for p in range(64):
                L = [(p >> 3 * i) & 7 for i in range(2)]
                new = [0, 0]
                for i in range(2):
                    new[bp[i]] = sum(((L[i] >> b) & 1) << ps[i][b] for b in range(3))
                m[p] = new[0] | new[1] << 3
            perms.append(m)
    ys = np.mean([y2[g] for g in perms], axis=0)
    Y = np.rint(ys * 21).astype(np.int64)
    log(f"n=2 dual*21 max rounding error {np.abs(ys * 21 - Y).max():.2e}")
    s = set_sums(tts2, Y, np.int64)
    feas = bool((s <= 21 * cnt2).all())
    lb = Fraction(int(np.dot(pnum2, Y)), 21 * RS ** 2)
    ub, lam, tot = exact_ub(cols2, a2, pnum2, RS ** 2, limit=10 ** 7)
    log(f"n=2 exact: dual y=Y/21 feasible over all {len(tts2)} supports: {feas}; C_2 >= {lb}")
    log(f"n=2 exact: rationalised primal gives C_2 <= {ub} (lambda={lam}); equal: {lb == ub}")
    log("n=2 dual Y[l0,l1] (times 21):")
    for l0 in range(8):
        log("   ", [int(Y[l0 + 8 * l1]) for l1 in range(8)])

    # best product weight at n=2, w(000)=0
    def prod_val(w):
        W = np.outer(w, w).T.reshape(-1)
        m = (set_sums(tts2, W, np.float64) / cnt2).max()
        return (np.dot(pnum1, w) / RS) ** 2 / m

    best = (0, None)
    for a in np.linspace(0.3, 1.0, 141):
        hw = [0, a, 1, a]
        w = np.array([hw[bin(v).count("1")] for v in range(8)])
        v = prod_val(w)
        if v > best[0]:
            best = (v, a)
    log(f"S3-symmetric family (0,a,1,a): best a = {best[1]:.3f}, (E_P w)^2/M_2 = {best[0]:.10f}")
    best3 = (0, None)
    for a in np.linspace(0.4, 1.0, 25):
        for c in np.linspace(0.3, 1.2, 31):
            hw = [0, a, 1, c]
            w = np.array([hw[bin(v).count("1")] for v in range(8)])
            v = prod_val(w)
            if v > best3[0]:
                best3 = (v, (a, c))
    log(f"S3-symmetric family (0,a,1,c) grid: best {best3[1]}, value {best3[0]:.10f}")
    # unrestricted 7-dim refinement (w(000)=0), cutting-plane working set
    work = {}
    rng = np.random.default_rng(7)
    a0 = best3[1]
    starts = [np.log(np.array([a0[0], a0[0], 1, a0[0], 1, 1, a0[1]]))]
    starts += [starts[0] + rng.normal(0, .15, 7) for _ in range(6)]
    gbest = (0, None)
    for th0 in starts:
        th = th0.copy()
        for _ in range(40):
            w = np.concatenate([[0], np.exp(th)])
            W = np.outer(w, w).T.reshape(-1)
            means = set_sums(tts2, W, np.float64) / cnt2
            for i in np.argsort(-means)[:30]:
                work[int(tts2[i])] = tt_bits(tts2[i], 64)
            Wm = np.array(list(work.values()), dtype=np.float64)
            Wm /= Wm.sum(axis=1, keepdims=True)

            def f(t):
                t = np.clip(t, -20, 5)
                w = np.concatenate([[0], np.exp(t)])
                W = np.outer(w, w).T.reshape(-1)
                return -2 * np.log(np.dot(pnum1, w) / RS) + np.log((Wm @ W).max())
            r = minimize(f, th, method="Nelder-Mead",
                         options={"maxiter": 6000, "xatol": 1e-10, "fatol": 1e-13})
            th = np.clip(r.x, -20, 5)
            w = np.concatenate([[0], np.exp(th)])
            if abs(np.log(prod_val(w)) + r.fun) < 1e-10:
                break
        v = prod_val(np.concatenate([[0], np.exp(th)]))
        if v > gbest[0]:
            gbest = (v, np.concatenate([[0], np.exp(th)]))
    w = gbest[1] / gbest[1].max()
    log(f"unrestricted product weight (float): value {gbest[0]:.10f}, root {gbest[0] ** .5:.10f}, "
        f"w = {np.round(w, 5).tolist()}")

    # ---------------- Part 2: n = 3 upper bound ----------------
    ms3, M3 = monomials(9, 3)
    Mf = M3.astype(np.float64)
    msz = Mf.sum(axis=1)
    pnum3 = pmass(3)
    P3 = pnum3 / RS ** 3
    used2 = [c for c, ai in zip(cols2, a2) if ai > 1e-12]
    cols3, keys = [], set()

    def add(c):
        key = np.packbits(c, bitorder="little").tobytes()
        if key not in keys and c.any():
            keys.add(key)
            cols3.append(c)
            return True
        return False

    for a in c1:
        for b in c1:
            for c in c1:
                add(np.einsum("i,j,k->kji", a, b, c).reshape(-1))
    for a in c1:
        for c in used2:
            cc = c.reshape(8, 8)  # [l1, l0]
            add(np.einsum("ab,c->cab", cc, a).reshape(-1))       # (l0,l1) pair, l2 single
            add(np.einsum("ab,c->acb", cc, a).reshape(-1))       # (l0,l2) pair, l1 single
            add(np.einsum("ab,c->abc", cc, a).reshape(-1))       # (l1,l2) pair, l0 single
    log(f"n=3: {len(ms3)} monomials, {len(cols3)} initial product columns")
    obj, a3, y3 = solve_lp(cols3, P3)
    log(f"n=3 products only: LP {obj:.10f} (C_1 C_2 = {34 / 33 * float(lb):.10f}), root {obj ** (1 / 3):.10f}")

    def to_coef(tt):
        f = tt.astype(np.uint8).copy()
        for i in range(9):
            st = 1 << i
            f = f.reshape(-1, 2 * st)
            f[:, st:] ^= f[:, :st]
            f = f.reshape(-1)
        idx = {m: k for k, m in enumerate(ms3)}
        coef = np.zeros(len(ms3), dtype=bool)
        for m in np.nonzero(f)[0]:
            coef[idx[int(m)]] = True
        return coef

    M3i = M3.astype(np.int64)

    def local_search(coef, y):
        c = (coef.astype(np.int64) @ M3i) % 2
        c = c.astype(np.float64)
        My = Mf @ y
        while True:
            s, k = y @ c, c.sum()
            cur = s / k if k > 0 else -1
            ns = s + My - 2 * (Mf @ (y * c))
            nk = k + msz - 2 * (Mf @ c)
            nm = np.where(nk > 0, ns / np.maximum(nk, 1), -1)
            j = int(np.argmax(nm))
            if nm[j] <= cur + 1e-12:
                return cur, c.astype(bool), coef
            c = np.abs(c - Mf[j])
            coef = coef.copy()
            coef[j] ^= True

    rng = np.random.default_rng(2024)
    tlimit = 1500
    for rnd in range(1000):
        obj, a3, y3 = solve_lp(cols3, P3)
        means = np.array([y3[c].mean() for c in cols3])
        seeds = [to_coef(cols3[i]) for i in np.argsort(-means)[:60]]
        found = 0
        for it in range(1500):
            if it < len(seeds):
                coef = seeds[it].copy()
                flips = rng.integers(0, len(ms3), size=rng.integers(0, 4))
            else:
                coef = seeds[rng.integers(len(seeds))].copy() if rng.random() < .7 else \
                    rng.random(len(ms3)) < .5
                flips = rng.integers(0, len(ms3), size=rng.integers(1, 6))
            for fj in flips:
                coef[fj] ^= True
            val, c, coef = local_search(coef, y3)
            if val > 1 + 1e-9 and add(c):
                found += 1
        log(f"  round {rnd}: {len(cols3)} cols, LP {obj:.10f} (root {obj ** (1 / 3):.10f}), new columns {found}")
        if found == 0 or time.time() - T0 > tlimit:
            break
    obj, a3, y3 = solve_lp(cols3, P3)
    used3 = [(c, ai) for c, ai in zip(cols3, a3) if ai > 1e-12]
    degs = [anf_degree(c) for c, _ in used3]
    ub3, lam3, tot3 = exact_ub([c for c, _ in used3], [ai for _, ai in used3], pnum3, RS ** 3)
    log(f"n=3: final LP {obj:.10f}; cover uses {len(used3)} supports, max ANF degree {max(degs)}")
    log(f"n=3 certified: C_3 <= {float(ub3):.10f}, C_3^(1/3) <= {float(ub3) ** (1 / 3):.10f}")
    log("done")


if __name__ == "__main__":
    main()
