#!/usr/bin/env python3
"""Side project 247, item (6): C_n for the uniform symmetric 2x2 GF(2) ensemble.

Letter v = (x,y,z) in GF(2)^3 (bit0=x, bit1=y, bit2=z); matrix [[x+z,z],[z,y+z]] (the hub
928331 coordinates, a linear bijection onto symmetric 2x2 matrices). rank = 0,1,2,2 by Hamming
weight, mu = 11/8, P(v) = rank(v)/11.  Q_n = uniform laws on nonempty supports of GF(2)
polynomials of degree <= n in the 3n bits (= codewords of RM(n,3n)).

C_n = min sum a_Q s.t. sum a_Q Q >= P^{(x)n};  dual: max E_{P^n} y / max_S mean_S(y), y >= 0.
Exact certification: any y >= 0 gives a lower bound (evaluated with integers over ALL supports);
any a >= 0 scaled to feasibility gives an upper bound (Fractions).
"""
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog, minimize

T0 = time.time()
RANK = [0, 1, 1, 2, 1, 2, 2, 2]
RS = 11  # sum of ranks over one block


def log(*a):
    print(f"[{time.time() - T0:7.1f}s]", *a, flush=True)


def codewords(N, deg):
    """All 2^dim truth tables (uint64, N<=6) of RM(deg, N), index 0 = zero word."""
    gens = []
    for m in range(1 << N):
        if bin(m).count("1") <= deg:
            tt = 0
            for p in range(1 << N):
                if p & m == m:
                    tt |= 1 << p
            gens.append(tt)
    arr = np.zeros(1, dtype=np.uint64)
    for g in gens:
        arr = np.concatenate([arr, arr ^ np.uint64(g)])
    return arr, len(gens)


POP8 = np.array([bin(i).count("1") for i in range(256)], dtype=np.int64)


def byte_tables(vals, dtype):
    npts = len(vals)
    tabs = []
    for j in range((npts + 7) // 8):
        t = np.zeros(256, dtype=dtype)
        for k in range(8):
            if 8 * j + k < npts:
                sel = (np.arange(256) >> k) & 1 == 1
                t[sel] += vals[8 * j + k]
        tabs.append(t)
    return tabs


def set_sums(tts, vals, dtype):
    tabs = byte_tables(vals, dtype)
    s = np.zeros(len(tts), dtype=dtype)
    for j, t in enumerate(tabs):
        s += t[((tts >> np.uint64(8 * j)) & np.uint64(255)).astype(np.int64)]
    return s


def popcounts(tts, npts):
    c = np.zeros(len(tts), dtype=np.int64)
    for j in range((npts + 7) // 8):
        c += POP8[((tts >> np.uint64(8 * j)) & np.uint64(255)).astype(np.int64)]
    return c


def pmass(n):
    """P^{(x)n} as integer numerators over RS^n, point p = sum l_i 8^i."""
    num = np.ones(8 ** n, dtype=np.int64)
    for p in range(8 ** n):
        q = p
        for _ in range(n):
            num[p] *= RANK[q & 7]
            q >>= 3
    return num


def tt_to_vec(tt, npts):
    return np.array([(int(tt) >> p) & 1 for p in range(npts)], dtype=np.float64)


def solve_lp(cols, npts, P):
    A = np.stack([tt_to_vec(t, npts) for t in cols], axis=1)
    A = A / A.sum(axis=0, keepdims=True)
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-P, bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    y = -res.ineqlin.marginals
    return res.fun, res.x, y


def exact_lb(y, tts, cnts, pnum, pden, scale=36):
    """Certified C_n >= E_P y' / max_S mean_S y' for y' = floor(y 2^scale)/2^scale."""
    Y = np.floor(np.maximum(y, 0) * 2.0 ** scale).astype(np.int64)
    return exact_ratio_int(Y, tts, cnts, pnum, pden)


def exact_ratio_int(Y, tts, cnts, pnum, pden):
    s = set_sums(tts, Y, np.int64)
    best = Fraction(0)
    arg = None
    for c in np.unique(cnts):
        if c == 0:
            continue
        idx = np.nonzero(cnts == c)[0]
        i = idx[np.argmax(s[idx])]
        f = Fraction(int(s[i]), int(c))
        if f > best:
            best, arg = f, int(tts[i])
    num = Fraction(int(np.dot(pnum, Y)), pden)
    return num / best, best, num, arg


def exact_ub(cols, a, npts, pnum, pden):
    V = [Fraction(0)] * npts
    tot = Fraction(0)
    for t, ai in zip(cols, a):
        if ai <= 0:
            continue
        fa = Fraction(float(ai))
        tot += fa
        pts = [p for p in range(npts) if (int(t) >> p) & 1]
        for p in pts:
            V[p] += fa / len(pts)
    lam = Fraction(0)
    for p in range(npts):
        if pnum[p]:
            assert V[p] > 0
            lam = max(lam, Fraction(int(pnum[p]), pden) / V[p])
    return lam * tot


def sym_group(n):
    """Point permutations from S3 on bits inside each block and S_n on blocks (n<=2)."""
    import itertools
    perms3 = list(itertools.permutations(range(3)))
    out = []
    blockperms = list(itertools.permutations(range(n)))
    for bp in blockperms:
        for ps in itertools.product(perms3, repeat=n):
            m = np.zeros(8 ** n, dtype=np.int64)
            for p in range(8 ** n):
                letters = [(p >> (3 * i)) & 7 for i in range(n)]
                new = [0] * n
                for i in range(n):
                    l = letters[i]
                    nl = 0
                    for b in range(3):
                        if (l >> b) & 1:
                            nl |= 1 << ps[i][b]
                    new[bp[i]] = nl
                m[p] = sum(new[i] << (3 * i) for i in range(n))
            out.append(m)
    return out


def main():
    res = {}
    # ---------------- n = 1 ----------------
    tts1, dim1 = codewords(3, 1)
    tts1 = tts1[1:]
    cnt1 = popcounts(tts1, 8)
    pnum1 = pmass(1)
    P1 = pnum1 / RS
    obj1, a1, y1 = solve_lp(list(tts1), 8, P1)
    lb1, mx1, _, _ = exact_lb(y1, tts1, cnt1, pnum1, RS)
    ub1 = exact_ub(list(tts1), a1, 8, pnum1, RS)
    log(f"n=1: {len(tts1)} supports; LP {obj1:.12f}; certified {float(lb1):.12f} <= C_1 <= {float(ub1):.12f}; 34/33 = {34/33:.12f}")
    log(f"n=1 dual weight y1 by letter: {np.round(y1, 6).tolist()}")
    # exact rational check of C_1 = 34/33 from the symmetric dual weight w(by Hamming wt)
    res["C1"] = (lb1, ub1)

    # ---------------- n = 2 ----------------
    tts2, dim2 = codewords(6, 2)
    tts2 = tts2[1:]
    cnt2 = popcounts(tts2, 64)
    log(f"n=2: RM(2,6) dim {dim2}, {len(tts2)} nonempty supports; min size {cnt2.min()}")
    pnum2 = pmass(2)
    P2 = pnum2 / RS ** 2
    cols = []
    for t1 in tts1:
        for t2 in tts1:
            tt = 0
            for p in range(64):
                if (int(t1) >> (p & 7)) & 1 and (int(t2) >> (p >> 3)) & 1:
                    tt |= 1 << p
            cols.append(np.uint64(tt))
    colset = set(int(c) for c in cols)
    for it in range(200):
        obj, a, y = solve_lp(cols, 64, P2)
        means = set_sums(tts2, y, np.float64) / cnt2
        mx = means.max()
        log(f"  round {it}: {len(cols)} cols, LP {obj:.12f}, max mean over all supports {mx:.12f}")
        if mx <= 1 + 1e-10:
            break
        order = np.argsort(-means)[:400]
        added = 0
        for i in order:
            if means[i] <= 1 + 1e-10:
                break
            if int(tts2[i]) not in colset:
                colset.add(int(tts2[i]))
                cols.append(tts2[i])
                added += 1
        if added == 0:
            break
    # symmetrise the dual (group maps supports to supports of equal degree; P invariant)
    G = sym_group(2)
    ys = np.mean([y[g] for g in G], axis=0)
    lb2, mx2, num2, arg2 = exact_lb(ys, tts2, cnt2, pnum2, RS ** 2)
    ub2 = exact_ub(cols, a, 64, pnum2, RS ** 2)
    log(f"n=2: certified {float(lb2):.12f} <= C_2 <= {float(ub2):.12f}; C_2^(1/2) in "
        f"[{float(lb2) ** .5:.10f}, {float(ub2) ** .5:.10f}]; C_1^2 = {(34/33) ** 2:.10f}")
    Ymat = ys.reshape(8, 8).T  # Ymat[l0, l1]
    sv = np.linalg.svd(Ymat, compute_uv=False)
    log(f"n=2 symmetrised dual y: singular values {np.round(sv, 6).tolist()}")
    for l0 in range(8):
        log("   y2[l0,:] =", np.round(Ymat[l0], 5).tolist())
    used = [(int(c), float(ai)) for c, ai in zip(cols, a) if ai > 1e-12]
    log(f"n=2 optimal cover uses {len(used)} supports; sizes "
        f"{sorted(set(bin(c).count('1') for c, _ in used))}")
    nonprod = 0
    prodset = set(int(c) for c in cols[:225])
    for c, ai in used:
        if c not in prodset:
            nonprod += 1
    log(f"   of which {nonprod} are not products of two degree-1 supports; their mass "
        f"{sum(ai for c, ai in used if c not in prodset):.6f} of {sum(ai for _, ai in used):.6f}")

    # ------------- product weights at n = 2 -------------
    def M2_full(w):
        W = np.outer(w, w).T.reshape(-1)  # point p = l0 + 8 l1 -> w[l0] w[l1]
        return (set_sums(tts2, W, np.float64) / cnt2).max()

    def prod_exact(w, scale=18):
        wi = np.floor(np.asarray(w) / max(w) * 2 ** scale).astype(np.int64)
        W = np.outer(wi, wi).T.reshape(-1)
        r, mx, num, arg = exact_ratio_int(W, tts2, cnt2, pnum2, RS ** 2)
        EPw = Fraction(int(np.dot(pnum1, wi)), RS)
        return r, wi, EPw, mx

    # n=1 optimal dual weight, symmetrised over S3
    G1 = sym_group(1)
    w1 = np.mean([y1[g] for g in G1], axis=0)
    r1, wi1, EPw1, mx1b = prod_exact(w1)
    m1 = max(Fraction(int(sum(wi1[p] for p in range(8) if (int(t) >> p) & 1)), int(c))
             for t, c in zip(tts1, cnt1))
    log(f"n=1 dual weight w1 (S3-symmetric) by letter: {np.round(w1 / w1.max(), 6).tolist()}")
    log(f"  E_P w1 / M_1(w1) = {float(EPw1 / m1):.10f};  (E_P w1)^2/M_2(w1) = {float(r1):.10f}, "
        f"root {float(r1) ** .5:.10f}")

    # best product weight: cutting-plane over a working set + Nelder-Mead in log w
    work = set()

    def neg(th, work_arr):
        w = np.exp(th)
        W = np.outer(w, w).T.reshape(-1)
        Wv = work_arr @ W
        return -2 * np.log(np.dot(P1, w)) + np.log(Wv.max())

    starts = [np.log(np.maximum(w1, 1e-3)), np.zeros(8),
              np.log(np.array([1e-3, .35, .35, 1, .35, 1, 1, .75])),
              np.log(np.maximum(np.sqrt(np.maximum(np.diag(Ymat), 0)), 1e-3))]
    rng = np.random.default_rng(1)
    starts += [rng.normal(0, .7, 8) for _ in range(8)]
    best = (Fraction(0), None)
    for s0 in starts:
        th = s0.copy()
        for rnd in range(30):
            w = np.exp(th)
            W = np.outer(w, w).T.reshape(-1)
            means = set_sums(tts2, W, np.float64) / cnt2
            top = np.argsort(-means)[:20]
            for i in top:
                work.add(int(tts2[i]))
            work_arr = np.array([tt_to_vec(t, 64) for t in work])
            work_arr = work_arr / work_arr.sum(axis=1, keepdims=True)
            r = minimize(neg, th, args=(work_arr,), method="Nelder-Mead",
                         options={"maxiter": 4000, "xatol": 1e-9, "fatol": 1e-12})
            th = r.x
            w = np.exp(th)
            full = np.log(M2_full(w)) - 2 * np.log(np.dot(P1, w))
            if abs(full - r.fun) < 1e-9:
                break
        rex, wi, EPw, mx = prod_exact(np.exp(th))
        if rex > best[0]:
            best = (rex, wi)
    rex, wi = best
    log(f"best product weight found at n=2 (normalised, by letter): {np.round(wi / wi.max(), 6).tolist()}")
    log(f"  certified (E_P w)^2/M_2(w) = {float(rex):.10f} (root {float(rex) ** .5:.10f}) "
        f"vs C_2 >= {float(lb2):.10f}")

    # hub 928331 weight w = (0, 7/20, 1, 3/4) by Hamming weight
    hw = [Fraction(0), Fraction(7, 20), Fraction(1), Fraction(3, 4)]
    wh = [hw[bin(v).count("1")] for v in range(8)]
    whi = np.array([int(x * 20) for x in wh], dtype=np.int64)
    EPh = Fraction(int(np.dot(pnum1, whi)), RS * 20)
    m1h = max(Fraction(int(sum(whi[p] for p in range(8) if (int(t) >> p) & 1)), int(c) * 20)
              for t, c in zip(tts1, cnt1))
    W = np.outer(whi, whi).T.reshape(-1)
    s = set_sums(tts2, W, np.int64)
    m2h = max(Fraction(int(s[i]), int(cnt2[i]) * 400) for i in
              [np.nonzero(cnt2 == c)[0][np.argmax(s[cnt2 == c])] for c in np.unique(cnt2)])
    log(f"hub weight: E_P w = {EPh} = {float(EPh):.8f}; M_1 = {m1h} = {float(m1h):.8f}; "
        f"M_2 = {m2h}, M_2^(1/2) = {float(m2h) ** .5:.8f}")
    log("done")


if __name__ == "__main__":
    main()
