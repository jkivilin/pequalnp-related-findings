#!/usr/bin/env python3
# Side project 244: brute force of the code lemma of pjscruggs 20354035.
# Part 1 (formal, every M): for P_M = sum_{T in ker M} prod_{T} q_i prod_{not T} (z_i+q_i),
#   the coefficient of prod_S q prod_{S^c} z is #{T in ker M, T subset S} mod 2. Check that this
#   count equals 2^{|S|-rank M_S} (rank via span size, computed independently), so the
#   coefficient is 1 iff the columns of S are independent, hence |S| <= d.
# Part 2 (concrete, triples): P_M on k blocks of binary triples with A = maj, z = base form in
#   {x, y, z, 1+x+y+z}, q = A + z. Over every M (and every base vector where feasible):
#   ANF degree <= k + d; on A^k, P_M = [columns of Q independent], Q = {i: z_i = 0};
#   failure on A^k depends only on |Q|; exact average error vs the lemma bound and vs my
#   closed form.
import sys
import itertools
import numpy as np
from fractions import Fraction as F
from math import comb

FAILS = []


def popcount_arr(n):
    return np.array([bin(i).count('1') for i in range(n)], dtype=np.int64)


# ---------------- Part 1 ----------------
def part1(k, d):
    K = 1 << k
    chunk = (1 << 25) // K
    pc = popcount_arr(K)
    N = 1 << (d * k)
    maxdeg_S = -1
    checked = 0
    for start in range(0, N, chunk):
        idx = np.arange(start, min(N, start + chunk), dtype=np.int64)
        cols = [(idx >> (d * i)) & ((1 << d) - 1) for i in range(k)]
        xorT = np.zeros((len(idx), K), dtype=np.int64)
        for T in range(1, K):
            low = (T & -T).bit_length() - 1
            xorT[:, T] = xorT[:, T ^ (1 << low)] ^ cols[low]
        cnt = (xorT == 0).astype(np.int64)
        span = np.left_shift(np.int64(1), xorT).astype(np.uint64)  # one-hot of the value (d<=6)
        for i in range(k):
            b = 1 << i
            for S in range(K):
                if S & b:
                    cnt[:, S] += cnt[:, S ^ b]
                    span[:, S] |= span[:, S ^ b]
        ss = np.bitwise_count(span).astype(np.int64)  # span size
        full = (np.int64(1) << pc)[None, :]
        if not np.all(cnt * ss == full):
            FAILS.append(f"part1 count*span != 2^|S| k={k} d={d}")
        indep = ss == full  # rank = |S|
        if not np.array_equal(cnt % 2 == 1, indep):
            FAILS.append(f"part1 parity != independence k={k} d={d}")
        odd = cnt % 2 == 1
        sizes = np.where(odd, pc[None, :], -1)
        m = int(sizes.max())
        maxdeg_S = max(maxdeg_S, m)
        if m > d:
            FAILS.append(f"part1 |S|>d with odd coefficient k={k} d={d}")
        checked += len(idx)
    return checked, maxdeg_S


print("== Part 1: formal coefficient check over every d x k matrix ==")
total = 0
for k in range(1, 7):
    for d in range(0, k + 2):
        if d * k > 25 or d > 6:
            continue
        n, m = part1(k, d)
        total += n
        print(f"k={k} d={d}: {n} matrices, max |S| with odd coefficient = {m} (<= d: {m <= d})")
        sys.stdout.flush()
print("Part 1 total matrices:", total)

# ---------------- Part 2 ----------------
BASES = ['x', 'y', 'z', '1+x+y+z']


def block_arrays(k):
    n = 3 * k
    pts = np.arange(1 << n, dtype=np.int64)
    A, Z = [], []
    for i in range(k):
        x = (pts >> (3 * i)) & 1
        y = (pts >> (3 * i + 1)) & 1
        z = (pts >> (3 * i + 2)) & 1
        maj = (x & y) ^ (x & z) ^ (y & z)
        forms = [x, y, z, 1 ^ x ^ y ^ z]
        A.append(maj.astype(bool))
        Z.append([f.astype(bool) for f in forms])
    return A, Z


def anf_degree(tt, n, pc):
    t = tt.astype(np.uint8).copy()
    for j in range(n):
        v = t.reshape(-1, 2, 1 << j)
        v[:, 1, :] ^= v[:, 0, :]
    nz = np.nonzero(t)[0]
    return int(pc[nz].max()) if len(nz) else -1


def kernel_sets(cols, k):
    ker = []
    for T in range(1 << k):
        s = 0
        for i in range(k):
            if T >> i & 1:
                s ^= cols[i]
        if s == 0:
            ker.append(T)
    return ker


def cols_indep(cols, S, k):
    basis = []
    for i in range(k):
        if S >> i & 1:
            v = cols[i]
            for b in basis:
                v = min(v, v ^ b)
            if v == 0:
                return False
            basis.append(v)
    return True


def pi_ind(s, d):
    """Pr[s uniform columns in GF(2)^d are independent]."""
    p = F(1)
    for i in range(s):
        p *= 1 - F(1, 2 ** (d - i)) if i < d else 0
    return p


def closed_form(k, d):
    """(mine) exact E_{M,base}[mu(P_M xor prod A)], E[mu(P_M)], failure on A^k."""
    pis = [F(1)]
    for i in range(k):
        pis.append(pis[-1] * (1 - F(1, 2 ** (d - i))) if i < d else F(0))
    err = F(0)
    mean = F(0)
    for n1 in range(k + 1):
        for nt in range(k - n1 + 1):
            nu = k - n1 - nt
            w = F(comb(k, n1) * comb(k - n1, nt) * 3 ** n1, 8 ** k)
            if nu == 0:
                pr1 = pis[nt]
                err += w * (1 - pr1)
            else:
                pr1 = pis[nt] * F(2 ** nt, 2 ** d) if nt <= d else F(0)
                err += w * pr1
            mean += w * pr1
    fail = sum(F(comb(k, s) * 3 ** (k - s), 4 ** k) * (1 - pis[s]) for s in range(k + 1))
    return err, mean, fail


def part2(k, d, base_vectors, matrices):
    n = 3 * k
    A, Z = block_arrays(k)
    pc = popcount_arr(1 << n)
    allA = np.logical_and.reduce(A)
    Aidx = np.nonzero(allA)[0]
    err_sum = F(0)
    mean_sum = F(0)
    fail_by_Qsize = {}
    maxdeg = -1
    configs = 0
    for bv in base_vectors:
        zs = [Z[i][bv[i]] for i in range(k)]
        qs = [A[i] ^ zs[i] for i in range(k)]
        # Q-size and Q set on A^k points
        Qmask = np.zeros(len(Aidx), dtype=np.int64)
        for i in range(k):
            Qmask |= (~zs[i][Aidx]).astype(np.int64) << i
        for cols in matrices:
            ker = kernel_sets(cols, k)
            P = np.zeros(1 << n, dtype=bool)
            for T in ker:
                term = np.ones(1 << n, dtype=bool)
                for i in range(k):
                    term &= qs[i] if (T >> i & 1) else A[i]
                P ^= term
            deg = anf_degree(P, n, pc)
            maxdeg = max(maxdeg, deg)
            if deg > k + d:
                FAILS.append(f"part2 degree {deg} > k+d k={k} d={d} cols={cols} bv={bv}")
            # pointwise on A^k
            ind = {S: cols_indep(cols, S, k) for S in range(1 << k)}
            pred = np.array([ind[int(s)] for s in Qmask], dtype=bool)
            if not np.array_equal(P[Aidx], pred):
                FAILS.append(f"part2 A^k value != independence k={k} d={d}")
            ndiff = int(np.count_nonzero(P ^ allA))
            err_sum += F(ndiff, 1 << n)
            mean_sum += F(int(np.count_nonzero(P)), 1 << n)
            for s in range(k + 1):
                sel = pc[Qmask] == s
                if sel.any():
                    fails = int(np.count_nonzero(~P[Aidx][sel]))
                    tot = int(np.count_nonzero(sel))
                    acc = fail_by_Qsize.setdefault(s, [0, 0])
                    acc[0] += fails
                    acc[1] += tot
            configs += 1
    return configs, maxdeg, err_sum / configs, mean_sum / configs, fail_by_Qsize


print()
print("== Part 2: concrete P_M on k blocks of triples ==")
rng = np.random.default_rng(244)
plans = []
for k in (1, 2, 3):
    for d in range(0, k + 2):
        bvs = list(itertools.product(range(4), repeat=k))
        mats = list(itertools.product(range(1 << d), repeat=k))
        plans.append((k, d, bvs, mats, 'all bases, all M'))
for d in (0, 1, 2):
    plans.append((4, d, list(itertools.product(range(4), repeat=4)),
                  list(itertools.product(range(1 << d), repeat=4)), 'all bases, all M'))
for d in (3, 4):
    bvs = [tuple(int(t) for t in rng.integers(0, 4, 4)) for _ in range(4)]
    plans.append((4, d, bvs, list(itertools.product(range(1 << d), repeat=4)), '4 random base vectors, all M'))
for (k, d, bvs, mats, desc) in plans:
    configs, maxdeg, err, mean, fq = part2(k, d, bvs, mats)
    cf_err, cf_mean, cf_fail = closed_form(k, d)
    bound = F(1, 2 ** d) * (F(3, 4) ** k - F(1, 2) ** k)
    ok_bound = err <= bound
    full = desc.startswith('all bases')
    ok_cf = (err == cf_err and mean == cf_mean) if full else True
    # failure on A^k given |Q| = s must equal 1 - pi(s) (M uniform), for every point
    ok_fq = True
    for s, (fails, tot) in fq.items():
        if F(fails, tot) != 1 - pi_ind(s, d):
            ok_fq = False
    if not ok_bound:
        FAILS.append(f"part2 error {err} > bound {bound} k={k} d={d}")
    if not ok_cf:
        FAILS.append(f"part2 closed form mismatch k={k} d={d}")
    if not ok_fq:
        FAILS.append(f"part2 failure-by-|Q| mismatch k={k} d={d}")
    print(f"k={k} d={d} ({desc}): {configs} configs, max ANF degree {maxdeg} <= k+d={k + d}; "
          f"avg error {err} <= bound {bound}: {ok_bound}; closed form match: {ok_cf if full else 'n/a'}; "
          f"failure | |Q|=s equals 1-pi(s) for all s: {ok_fq}")
    sys.stdout.flush()

print()
print("== (mine) closed-form values for the application d = floor(.6k) ==")
for k in (5, 10, 20, 50, 100, 120):
    d = (6 * k) // 10
    err, mean, fail = closed_form(k, d)
    rel_mean = mean * 2 ** k
    bound = 1 + F(1, 2 ** d) * (F(3, 2) ** k - 1)
    ok = rel_mean <= bound
    if not ok:
        FAILS.append(f"application mean bound k={k}")
    print(f"k={k} d={d}: mean/2^-k = {float(rel_mean):.6g} (lemma bound {float(bound):.6g}, ok {ok}); "
          f"uniform failure on A^k = {float(fail):.3e} (<= (5/4)^k 2^-d = {float(F(5, 4) ** k / 2 ** d):.3e})")

print()
print("FAILED:", FAILS if FAILS else "none")
