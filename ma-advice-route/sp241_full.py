#!/usr/bin/env python3
"""Side project 241, item (7): exact tests of 20353044 (one full block).

K1 Walsh transform of random nondegenerate binary quadratics Q (n even <= 10):
   |F_hat| = 2^(-n/2) and the sign is (-1)^Q* with Q* quadratic of polar B^-1.
K2 M_L = ((-1)^(u.Lv))_{|u|,|v|<=a} for random invertible L, every n <= 10:
   (i) E = ((Lv)^u) has odd determinant (GF(2) rank full);
   (ii) M_L full rank mod a 31-bit prime (=> nonsingular over Q);
   (iii) n <= 8: exact Bareiss det(M_L) = prod_u (-2)^|u| * det(E);
   also beyond the post: every a <= n for n <= 7.
K3 actual target matrix: rows |u| <= a, columns 1+v, F = (-1)^Q random
   nondegenerate Q: rank mod p = B.
K4 upper bound: polar of sum_{i<j} x_i x_j is I+11^T, invertible iff n even;
   C(|x|,2) mod 2 bent for even n; central-window integer interpolation of
   degree d: B <= disagreements <= 2B (n even <= 40, all d), integer multilinear
   coefficients of degree <= d (n <= 12, Moebius).
K5 exact minimum disagreements over all invertible affine changes:
   n = 4 all d; n = 6, d in {4, 5}. Must lie in [B, 2B].
"""
import sys
import random
import itertools
from fractions import Fraction
from math import comb
import numpy as np

PC = np.bitwise_count
P31 = 2147483629


def gf2_rank_rows(rows, ncols):
    rows = [r for r in rows]
    r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i] >> col & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pr = rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> col & 1:
                rows[i] ^= pr
        r += 1
    return r


def rand_invertible(n, rng):
    while True:
        rows = [rng.getrandbits(n) for _ in range(n)]
        if gf2_rank_rows(rows, n) == n:
            return rows


def matvec(rows, x):
    return sum(((bin(rows[i] & x).count("1") & 1) << i) for i in range(len(rows)))


def rank_modp(A, p=P31):
    A = np.array(A, dtype=np.int64) % p
    m, ncol = A.shape
    r = 0
    for c in range(ncol):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        piv = r + nz[0]
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        f = A[:, c].copy()
        f[r] = 0
        A = (A - (f[:, None] * A[r][None, :]) % p) % p
        r += 1
        if r == m:
            break
    return r


def bareiss_det(M):
    M = [list(map(int, row)) for row in M]
    n = len(M)
    if n == 0:
        return 1
    prev, sign = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def wht(a):
    a = np.array(a, dtype=np.int64).copy()
    N = len(a)
    h = 1
    while h < N:
        a = a.reshape(-1, 2, h)
        x, y = a[:, 0].copy(), a[:, 1].copy()
        a[:, 0], a[:, 1] = x + y, x - y
        a = a.reshape(N)
        h *= 2
    return a


def ball(n, a):
    return [m for m in range(1 << n) if bin(m).count("1") <= a]


def rand_nondeg_quadratic(n, rng):
    while True:
        A = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                A[i][j] = rng.getrandbits(1)
        Brows = [sum((A[i][j] | A[j][i]) << j for j in range(n)) for i in range(n)]
        if gf2_rank_rows(Brows, n) == n:
            lin = rng.getrandbits(n)
            c = rng.getrandbits(1)
            return A, Brows, lin, c


def quad_table(n, A, lin, c):
    xs = np.arange(1 << n)
    q = np.full(1 << n, c, dtype=np.int64)
    for i in range(n):
        q ^= (xs >> i & 1) & (lin >> i & 1)
        for j in range(i + 1, n):
            if A[i][j]:
                q ^= (xs >> i & 1) & (xs >> j & 1)
    return q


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


def K1(rng, log):
    cnt = 0
    for n in (2, 4, 6, 8, 10):
        for _ in range(10):
            A, Brows, lin, c = rand_nondeg_quadratic(n, rng)
            q = quad_table(n, A, lin, c)
            W = wht(1 - 2 * q)
            assert np.all(np.abs(W) == 1 << (n // 2))
            qs = (W < 0).astype(np.int64)
            Binv = gf2_inv(Brows, n)
            ws = np.arange(1 << n)
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    ei, ej = 1 << i, 1 << j
                    dd = qs ^ qs[ws ^ ei] ^ qs[ws ^ ej] ^ qs[ws ^ ei ^ ej]
                    assert np.all(dd == (Binv[i] >> j & 1))
            cnt += 1
    log(f"K1 PASS: {cnt} random nondegenerate quadratics (n=2..10): flat Walsh, dual quadratic with polar B^-1")


def K2(rng, log):
    cnt = cntx = 0
    for n in range(1, 11):
        alist = list(range(0, (n - 1) // 2 + 1))
        extra = list(range((n - 1) // 2 + 1, n + 1)) if n <= 7 else []
        for a in alist + extra:
            U = ball(n, a)
            reps = 6 if len(U) <= 100 else 2
            for _ in range(reps):
                L = rand_invertible(n, rng)
                Lv = [matvec(L, v) for v in U]
                # E rows over GF(2): row u has bit k set iff (L v_k)^u = 1
                Erows = [sum(1 << k for k, z in enumerate(Lv) if (z & u) == u) for u in U]
                assert gf2_rank_rows(Erows, len(U)) == len(U), "det E even"
                ML = [[-1 if bin(u & z).count("1") & 1 else 1 for z in Lv] for u in U]
                assert rank_modp(ML) == len(U), "M_L singular mod p"
                if n <= 8 and len(U) <= 93:
                    dM = bareiss_det(ML)
                    Emat = [[1 if (z & u) == u else 0 for z in Lv] for u in U]
                    dE = bareiss_det(Emat)
                    assert dE % 2 == 1
                    assert dM == dE * np.prod([(-2) ** bin(u).count("1") for u in U], dtype=object)
                if a in alist:
                    cnt += 1
                else:
                    cntx += 1
    log(f"K2 PASS: {cnt} random invertible L in the post's range a <= (n-1)/2 (n=1..10), "
        f"{cntx} beyond it (a up to n, n <= 7): det E odd, M_L nonsingular, det identity exact for n <= 8")


def K3(rng, log):
    cnt = 0
    for n in (2, 4, 6, 8, 10):
        for d in range(0, n):
            a = (n - d - 1) // 2
            U = ball(n, a)
            A, Brows, lin, c = rand_nondeg_quadratic(n, rng)
            W = wht(1 - 2 * quad_table(n, A, lin, c))  # 2^n F_hat
            full = (1 << n) - 1
            Mx = [[int(W[u ^ full ^ v]) // (1 << (n // 2)) for v in U] for u in U]
            assert all(abs(e) == 1 for row in Mx for e in row)
            assert rank_modp(Mx) == len(U)
            cnt += 1
    log(f"K3 PASS: {cnt} (n,d) pairs, n even <= 10: rank of the target block (rows |u|<=a, cols 1+v) = B")


def newton_interp(vals):
    """Forward differences of vals[0..d] at k0: P(k) = sum_j delta_j C(k-k0, j)."""
    diffs, cur = [], list(vals)
    while cur:
        diffs.append(cur[0])
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    return diffs


def binom_gen(x, j):
    num = 1
    for i in range(j):
        num *= (x - i)
    den = 1
    for i in range(1, j + 1):
        den *= i
    assert num % den == 0
    return num // den


def sym_construction(n, d):
    t = lambda k: (k * (k - 1) // 2) % 2
    best = None
    for k0 in range(0, n - d + 1):
        delta = newton_interp([t(k) for k in range(k0, k0 + d + 1)])
        P = lambda k: sum(dj * binom_gen(k - k0, j) for j, dj in enumerate(delta))
        dis = sum(comb(n, k) for k in range(n + 1) if P(k) != t(k))
        if best is None or dis < best[0]:
            best = (dis, k0, delta)
    return best


def K4(log):
    for n in range(2, 13):
        J = [((1 << n) - 1) ^ (1 << i) for i in range(n)]
        assert (gf2_rank_rows(J, n) == n) == (n % 2 == 0)
        xs = np.arange(1 << n)
        q = (PC(xs) * (PC(xs) - 1) // 2) % 2
        W = wht(1 - 2 * q.astype(np.int64))
        assert (np.all(np.abs(W) == 2 ** (n / 2)) if n % 2 == 0 else True)
    rows = []
    for n in range(2, 41, 2):
        for d in range(0, n):
            a = (n - d - 1) // 2
            B = sum(comb(n, j) for j in range(a + 1))
            dis, k0, delta = sym_construction(n, d)
            assert B <= dis <= 2 * B, (n, d, B, dis)
            rows.append((n, d, B, dis))
            if n <= 12:
                xs = np.arange(1 << n)
                k = PC(xs)
                vals = np.array([sum(dj * binom_gen(int(kk) - k0, j) for j, dj in enumerate(delta))
                                 for kk in range(n + 1)], dtype=object)[k]
                # Moebius: multilinear coefficients
                coef = vals.copy()
                for i in range(n):
                    sel = (xs >> i) & 1 == 1
                    coef[sel] = coef[sel] - coef[xs[sel] ^ (1 << i)]
                deg_ok = all(coef[m] == 0 for m in range(1 << n) if bin(m).count("1") > d)
                assert deg_ok and all(isinstance(cc, int) for cc in coef)
    ratios = [Fraction(r[3], r[2]) for r in rows]
    log(f"K4 PASS: polar I+11^T invertible iff n even (n<=12); C(|x|,2) mod 2 bent (even n<=12); "
        f"central-window interpolant: B <= disagreements <= 2B for all {len(rows)} (n even <= 40, d < n); "
        f"integer coefficients, degree <= d (n <= 12); disagreements/B in [{float(min(ratios)):.3f}, {float(max(ratios)):.3f}]")
    for n in (10, 20, 40):
        sel = [r for r in rows if r[0] == n][:: max(1, n // 5)]
        log("   n=%d: " % n + "; ".join(f"d={d}: B={B} constr={dis}" for (_, d, B, dis) in sel))


def alt_forms_orbits(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    idx = {p: k for k, p in enumerate(pairs)}
    def perm_form(f, pi):
        g = 0
        for (i, j), k in idx.items():
            if f >> k & 1:
                a, b = sorted((pi[i], pi[j]))
                g |= 1 << idx[(a, b)]
        return g
    gens = [tuple(list(range(i)) + [i + 1, i] + list(range(i + 2, n))) for i in range(n - 1)]
    seen = set()
    reps = []
    for f in range(1 << len(pairs)):
        if f in seen:
            continue
        orbit = {f}
        stack = [f]
        while stack:
            g = stack.pop()
            for pi in gens:
                h = perm_form(g, pi)
                if h not in orbit:
                    orbit.add(h)
                    stack.append(h)
        seen |= orbit
        rows = [0] * n
        for (i, j), k in idx.items():
            if f >> k & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        if gf2_rank_rows(rows, n) == n:
            reps.append((f, pairs, len(orbit)))
    return reps


def consistent(Xcols, fvec):
    """Is fvec in the Q-span of the columns? Exact (Fraction) elimination."""
    m = len(fvec)
    cols = [list(map(Fraction, c)) for c in Xcols] + [list(map(Fraction, fvec))]
    A = [[cols[j][i] for j in range(len(cols))] for i in range(m)]
    r = 0
    piv_cols = []
    for c in range(len(cols)):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
    return len(cols) - 1 not in piv_cols


def exact_rank(rows):
    A = [list(map(Fraction, r)) for r in rows]
    m, r = len(A), 0
    for c in range(len(A[0]) if m else 0):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def mindis(n, qtab, d, start, stop):
    N = 1 << n
    W = wht(1 - 2 * qtab)  # N * f_hat of the sign; bit f = (1-sign)/2: high part = -sign_high/2
    high = [w for w in range(N) if bin(w).count("1") > d]
    fvec = [int(W[w]) for w in high]
    chi = {x: [(-1 if bin(w & x).count("1") & 1 else 1) for w in high] for x in range(N)}
    for k in range(start, stop + 1):
        for S in itertools.combinations(range(N), k):
            Xc = [chi[x] for x in S]
            if k and rank_modp(np.array(Xc).T) < k and exact_rank(Xc) < k:
                continue  # dependent over Q: a proper subset was already tried at smaller k
            if rank_modp(np.array(Xc + [fvec]).T) == k and consistent(Xc, fvec):
                return k
    return None


def K5(log):
    res = []
    for n, dlist in ((4, [0, 1, 2, 3]), (6, [4, 5])):
        reps = alt_forms_orbits(n)
        for d in dlist:
            a = (n - d - 1) // 2
            B = sum(comb(n, j) for j in range(a + 1))
            vals = []
            for f, pairs, osz in reps:
                A = [[0] * n for _ in range(n)]
                for k, (i, j) in enumerate(pairs):
                    if f >> k & 1:
                        A[i][j] = 1
                q = quad_table(n, A, 0, 0)
                m = mindis(n, q, d, 0, 2 * B)  # from 0: also tests the lower bound B
                assert m is not None and B <= m <= 2 * B
                vals.append(m)
            res.append((n, d, B, min(vals), max(vals), len(reps)))
    for (n, d, B, lo, hi, nr) in res:
        log(f"K5 n={n} d={d}: B={B}, 2B={2*B}; exact min disagreements over {nr} permutation classes of "
            f"nondegenerate quadratics: min {lo}, max {hi}  (affine optimum = {lo})")
    log("K5 PASS: exact optimum (searched from size 0) within [B, 2B] in every case")


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 241)
    log = lambda s: print(s, flush=True)
    K1(rng, log)
    K3(rng, log)
    K4(log)
    K5(log)
    K2(rng, log)
    log("ALL PASS")


if __name__ == "__main__":
    main()
