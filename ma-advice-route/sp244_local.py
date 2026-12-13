#!/usr/bin/env python3
# Side project 244: local and small-k checks for pjscruggs 20353983 (B) and 20354035 (C).
# (B2) base-half exchange, (B3) the B test sets, (B4) rank = A/2 + (3/2) E 1_B,
# truncated-product A^k test brute force, B parity test brute force, and the
# coefficient-selection obstruction (B6).
import itertools
import numpy as np
from fractions import Fraction as F
from math import comb

FAILS = []


def ok(cond, msg):
    print(("PASS  " if cond else "FAIL  ") + msg)
    if not cond:
        FAILS.append(msg)


TRIPLES = list(itertools.product((0, 1), repeat=3))  # (x, y, z)
maj = lambda v: (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2])
BASE = {'x': lambda v: v[0], 'y': lambda v: v[1], 'z': lambda v: v[2],
        '1+x+y+z': lambda v: 1 ^ v[0] ^ v[1] ^ v[2]}


def rank2(m):
    (a, b), (c, d) = m
    if (a * d - b * c) % 2:
        return 2
    return 0 if (a, b, c, d) == (0, 0, 0, 0) else 1


def mat(v):
    x, y, z = v
    return ((x ^ z, z), (z, y ^ z))


w = {0: F(0), 1: F(7, 20), 2: F(1), 3: F(3, 4)}
print("== setup ==")
ranks = {v: rank2(mat(v)) for v in TRIPLES}
ok(all(ranks[v] == [0, 1, 2, 2][sum(v)] for v in TRIPLES), "GF(2) ranks of [[x+z,z],[z,y+z]] are 0,1,2,2 by weight")
ok(all((ranks[v] == 2) == (maj(v) == 1) for v in TRIPLES), "rank-two set A = {maj = 1} = weight >= 2")
ER = F(sum(ranks.values()), 8)
ERW = F(sum(ranks[v] * w[sum(v)] for v in TRIPLES), 8)
ok(ER == F(11, 8) and ERW / ER == F(171, 220), f"E rank = {ER}, E[rank w]/E[rank] = {ERW / ER}")

print("== (B2) random base affine half ==")
Aset = {v for v in TRIPLES if maj(v)}
exch_of = {}
for name, f in BASE.items():
    supp = {v for v in TRIPLES if f(v)}
    sd = supp ^ Aset
    inA = sd & Aset
    ok(len(sd) == 2 and len(inA) == 1, f"base {name}: supp(z) xor A = {sorted(sd)} (one member of A, one outsider)")
    for v in Aset:
        if f(v) == 0:
            exch_of.setdefault(v, []).append(name)
    classes = {}
    for v in TRIPLES:
        zz, qq = f(v), f(v) ^ maj(v)
        lab = {(1, 0): '1', (0, 1): 't', (1, 1): '1+t', (0, 0): '0'}[(zz, qq)]
        classes[lab] = classes.get(lab, 0) + 1
    ok(classes == {'1': 3, 't': 1, '1+t': 1, '0': 3}, f"base {name}: factor classes {classes} (sizes 3,1,1,3)")
    ok(sum(f(v) ^ maj(v) for v in TRIPLES) == 2, f"base {name}: beta = Pr[q=1] = 1/4")
ok(all(len(exch_of.get(v, [])) == 1 for v in Aset),
   f"each member of A has z=0 for exactly one of the 4 bases: {exch_of} => |Q| ~ Bin(k,1/4) on every point of A^k")

print("== (B3) B test sets ==")
singles = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
for s in singles:
    comp = {(0, 0, 0), s}
    lin = all(tuple(a ^ b for a, b in zip(u, v)) in comp for u in comp for v in comp)
    # ANF degree of the failure indicator 1[v in comp]
    tt = np.array([1 if v in comp else 0 for v in itertools.product((0, 1), repeat=3)], dtype=np.uint8)
    # index order: bits (x,y,z) with x the most significant in itertools order; ANF degree is order-free
    t = tt.copy()
    for j in range(3):
        v = t.reshape(-1, 2, 1 << j)
        v[:, 1, :] ^= v[:, 0, :]
    deg = max(bin(i).count('1') for i in range(8) if t[i])
    ok(lin and deg == 2, f"singleton {s}: complement {{000,{s}}} is a linear line (codim 2), failure indicator degree {deg}")

print("== (B4) rank = (1/2) 1_A + (3/2) E_s 1_{B_s} ==")
for v in TRIPLES:
    val = F(maj(v), 2) + F(3, 2) * F(sum(1 for s in singles if v not in ((0, 0, 0), s)), 3)
    ok(val == ranks[v], f"v={v}: {val} = rank {ranks[v]}")
print("   term means: (1/2)*1/2 = 1/4 and (3/2)*3/4 = 9/8, sum 11/8:", F(1, 4) + F(9, 8) == F(11, 8))


# ---------------- truncated product (20353827/20353983) on k blocks ----------------
def block_vals(k):
    n = 3 * k
    pts = np.arange(1 << n, dtype=np.int64)
    out = []
    for i in range(k):
        x = (pts >> (3 * i)) & 1
        y = (pts >> (3 * i + 1)) & 1
        z = (pts >> (3 * i + 2)) & 1
        m = (x & y) ^ (x & z) ^ (y & z)
        out.append((m, [x, y, z, 1 ^ x ^ y ^ z]))
    return out


def anf_degree(tt, n):
    t = tt.astype(np.uint8).copy()
    for j in range(n):
        v = t.reshape(-1, 2, 1 << j)
        v[:, 1, :] ^= v[:, 0, :]
    nz = np.nonzero(t)[0]
    return max(bin(int(i)).count('1') for i in nz) if len(nz) else -1


print("== truncated-product A^k test, brute force ==")
for k in (1, 2, 3):
    bv_list = list(itertools.product(range(4), repeat=k))
    blocks = block_vals(k)
    n = 3 * k
    allA = np.ones(1 << n, dtype=bool)
    for m, _ in blocks:
        allA &= m.astype(bool)
    for j in range(0, k + 1):
        maxdeg, good = -1, True
        diff_tot = 0
        for bv in bv_list:
            # polynomial in t mod t^(j+1), coefficients as boolean arrays
            coeffs = [np.ones(1 << n, dtype=bool)] + [np.zeros(1 << n, dtype=bool) for _ in range(j)]
            lcount = np.zeros(1 << n, dtype=np.int64)
            zero_or_bad = np.zeros(1 << n, dtype=bool)
            hcount = np.zeros(1 << n, dtype=np.int64)
            for i in range(k):
                m, forms = blocks[i]
                z = forms[bv[i]].astype(bool)
                q = z ^ m.astype(bool)
                new = [c & z for c in coeffs]
                for a in range(1, j + 1):
                    new[a] ^= coeffs[a - 1] & q
                coeffs = new
                lcount += (~z & q)
                zero_or_bad |= (~z & ~q)
                hcount += q
            P = np.zeros(1 << n, dtype=bool)
            for c in coeffs:
                P ^= c
            deg = anf_degree(P, n)
            maxdeg = max(maxdeg, deg)
            if deg > k + j:
                good = False
            # on A^k: P = [l <= j]
            if not np.array_equal(P[allA], (lcount <= j)[allA]):
                good = False
            # differences only where no zero factor and h = l + r > j
            diff = P ^ allA
            if np.any(diff & (zero_or_bad | (hcount <= j))):
                good = False
            diff_tot += int(diff.sum())
            if int(np.count_nonzero(~zero_or_bad & (hcount > j))) != sum(comb(k, h) * 2 ** h * 3 ** (k - h) for h in range(j + 1, k + 1)):
                good = False
        ok(good, f"k={k} j={j}: all {len(bv_list)} base vectors: degree <= k+j (max {maxdeg}); P=[l<=j] on A^k; "
                 f"differences inside the sum_(h>j) C(k,h)2^h3^(k-h) set; total diffs {diff_tot}")

print("== B parity test, brute force (n blocks, c checks, every singleton choice and check matrix) ==")
for n_bl, c in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2)]:
    nb = 3 * n_bl
    pts = np.arange(1 << nb, dtype=np.int64)
    tot_mean = F(0)
    cnt = 0
    good = True
    maxdeg = -1
    for svec in itertools.product(range(3), repeat=n_bl):
        fails, inB = [], np.ones(1 << nb, dtype=bool)
        for i in range(n_bl):
            x = (pts >> (3 * i)) & 1
            y = (pts >> (3 * i + 1)) & 1
            z = (pts >> (3 * i + 2)) & 1
            coords = [x, y, z]
            others = [coords[t] for t in range(3) if t != svec[i]]
            f = ((1 ^ others[0]) & (1 ^ others[1])).astype(bool)  # v in {000, e_s}
            fails.append(f)
            inB &= ~f
        for N in itertools.product(range(1 << n_bl), repeat=c):
            passv = np.ones(1 << nb, dtype=bool)
            for row in N:
                syn = np.zeros(1 << nb, dtype=bool)
                for i in range(n_bl):
                    if row >> i & 1:
                        syn ^= fails[i]
                passv &= ~syn
            if np.any(inB & ~passv):
                good = False
            deg = anf_degree(passv, nb)
            maxdeg = max(maxdeg, deg)
            if deg > 2 * c:
                good = False
            tot_mean += F(int(passv.sum()), 1 << nb)
            cnt += 1
    mean = tot_mean / cnt
    exact = F(3, 4) ** n_bl + (1 - F(3, 4) ** n_bl) / 2 ** c
    ok(good and mean == exact, f"n={n_bl} c={c}: pass >= 1_B pointwise, degree <= 2c (max {maxdeg}), "
                               f"mean {mean} = (3/4)^n + (1-(3/4)^n)2^-c")

print("== (B6) coefficient selection over symmetric truncations ==")
for k in range(4, 15):
    l = k // 4
    worst_ok = True
    # error count of coefficient vector c (bits a = 0..k): sum over (l', r) with no zero factor
    pats = [(lp, r) for lp in range(k + 1) for r in range(k - lp + 1)]
    mult = {(lp, r): comb(k, lp) * comb(k - lp, r) * 3 ** (k - lp - r) for (lp, r) in pats}
    best_by_top = {}
    for cvec in range(1 << (k + 1)):
        cbits = [(cvec >> a) & 1 for a in range(k + 1)]
        err = 0
        for (lp, r) in pats:
            val = sum(cbits[a] * comb(r, a - lp) for a in range(lp, min(k, lp + r) + 1)) % 2
            if val != (1 if r == 0 else 0):
                err += mult[(lp, r)]
        top = max([a for a in range(k + 1) if cbits[a]], default=-1)
        best_by_top[top] = min(best_by_top.get(top, err), err)
        # the post's lower bound
        if cbits[l] == 0:
            lb = comb(k, l) * 3 ** (k - l)
        else:
            h = next((a for a in range(l + 1, k + 1) if cbits[a] == 0), None)
            if h is None:
                lb = 0
            else:
                s = max(l, h // 2)
                lb = comb(k, h) * comb(h, s) * 3 ** (k - h)
                # those inputs are false positives
                val = sum(cbits[a] * comb(h - s, a - s) for a in range(s, h + 1)) % 2
                if val != 1:
                    worst_ok = False
        if err < lb:
            worst_ok = False
    prefix = []
    run = 10 ** 30
    for top in range(-1, k + 1):
        run = min(run, best_by_top.get(top, run))
        prefix.append((top, run / 4 ** k))
    ok(worst_ok, f"k={k}: every c in {{0,1}}^(k+1) has error count >= the post's bound; "
                 f"min error/4^k with top index <= a: " + ", ".join(f"a={t}:{v:.3g}" for t, v in prefix if t >= l))

# ratio claim for h <= 2l: C(k-l,h-l) >= 3^(h-l), l = floor(k/4); identity C(k,h)C(h,l) = C(k,l)C(k-l,h-l)
good = True
for k in range(4, 1201):
    l = k // 4
    for h in range(l + 1, 2 * l + 1):
        if comb(k, h) * comb(h, l) != comb(k, l) * comb(k - l, h - l) or comb(k - l, h - l) < 3 ** (h - l):
            good = False
ok(good, "for 4<=k<=1200, l=floor(k/4), l<h<=2l: identity holds and C(k-l,h-l) >= 3^(h-l)")

print()
print("FAILED:", FAILS if FAILS else "none")
