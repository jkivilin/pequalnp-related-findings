#!/usr/bin/env python3
"""Exact small checks for the quadratic affine sampler and the block attack.

Coins (z, y): z in GF(2^k), y in {0,1}^j.  Advice a in {0,1}^n, n = l + j, l <= k, k <= n <= 2k.
H_z is the GF(2)-linear map {0,1}^n -> {0,1}^j whose transpose is
    H_z^T(w) = (first l bits of u*z + v*z^2, w),   w = (u, v) split into two zero-padded chunks.
Sample mean of a row f under advice a:  S(a) = mean over z of f(z, H_z(a)).
Checks (all exact, rational arithmetic):
 A. fibers: for every advice frequency alpha != 0, #{(z, w): H_z^T(w) = alpha} <= 2 * 2^(k-l);
    alpha = 0 has exactly the K pairs (z, 0).
 B. for every z, a -> H_z(a) is balanced (each y has 2^(n-j) preimages), so mean_a S(a) = mean f.
 C. Var_a S <= 2^(1-l) * E_z Var_y f(z, .) <= 2^(1-l) * Var f, for Boolean f:
    ALL Boolean f when K*J <= 16, otherwise random f of several densities.
 D. #{a : |S(a) - mean f| >= 1/6} <= 18 * 2^(n-l), same f.
 E. block attack (k >= 3): advice blocks by the first l+1 bits; the row
    R = union over a in the block of {(z, H_z(a))}, restricted to the first 5K/8 values of z,
    has density <= 5/16 and every a in the block sees exactly 5/8; the complement has density
    >= 11/16 and is seen at exactly 3/8."""
import itertools, random, sys
from fractions import Fraction as Fr

IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}
def gmul(a, b, k):
    r = 0
    for i in range(k):
        if (b >> i) & 1: r ^= a << i
    for i in range(2 * k - 2, k - 1, -1):
        if (r >> i) & 1: r ^= IRR[k] << (i - k)
    return r
def par(x): return bin(x).count("1") & 1

def build(k, j, l):
    """Return HT[z][w] in {0,1}^n (int, prefix in the high l bits) and H[z][a] in {0,1}^j."""
    K = 1 << k; n = l + j
    ju = min(j, k); jv = j - ju                    # w = (u-part: ju bits, v-part: jv bits)
    HT = []
    for z in range(K):
        row = []
        z2 = gmul(z, z, k)
        for w in range(1 << j):
            u = (w >> jv) << (k - ju)              # zero-padded to k bits
            v = (w & ((1 << jv) - 1)) << (k - jv) if jv else 0
            t = gmul(u, z, k) ^ gmul(v, z2, k)
            row.append(((t >> (k - l)) << j) | w)  # first l bits, then w
        HT.append(row)
    H = [[sum(par(a & HT[z][1 << i]) << i for i in range(j)) for a in range(1 << n)]
         for z in range(K)]
    for z in range(K):                              # transpose identity on all (a, w)
        for a in range(1 << n):
            for w in range(1 << j):
                assert par(H[z][a] & w) == par(a & HT[z][w])
    return HT, H

random.seed(7)
PARAMS = [(2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2), (2, 3, 1), (3, 1, 2), (3, 1, 3), (3, 2, 1),
          (3, 2, 2), (3, 2, 3), (3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 4, 1), (3, 4, 2), (3, 5, 1),
          (4, 1, 3), (4, 2, 2), (4, 2, 3), (4, 3, 2), (4, 3, 3), (4, 4, 2), (4, 5, 1)]
tot_f = 0; tot_fib = 0; tot_blk = 0
for (k, j, l) in PARAMS:
    n = l + j; K = 1 << k; J = 1 << j; N = 1 << n
    assert l <= k and k <= n <= 2 * k and 1 <= j < n
    HT, H = build(k, j, l)
    # A
    cnt = {}
    for z in range(K):
        for w in range(J):
            cnt[HT[z][w]] = cnt.get(HT[z][w], 0) + 1
    assert cnt[0] == K
    mx = max(c for al, c in cnt.items() if al != 0)
    assert mx <= 2 * (1 << (k - l)), (k, j, l, mx)
    tot_fib += len(cnt)
    # B
    for z in range(K):
        c = [0] * J
        for a in range(N): c[H[z][a]] += 1
        assert all(x == N // J for x in c)
    # C, D
    cells = K * J
    if cells <= 16: fs = range(1 << cells); mode = "all"
    else:
        fs = [sum((random.random() < d) << i for i in range(cells))
              for d in (1/3, 1/2, 2/3) for _ in range(40)]; mode = "random"
    worst = Fr(0); nf = 0
    for fb in fs:
        f = lambda z, y: (fb >> (z * J + y)) & 1
        mu = Fr(bin(fb).count("1"), cells)
        var = mu * (1 - mu)
        ezvar = Fr(0)
        for z in range(K):
            m = Fr(sum(f(z, y) for y in range(J)), J); ezvar += m * (1 - m)
        ezvar /= K
        S = [Fr(sum(f(z, H[z][a]) for z in range(K)), K) for a in range(N)]
        assert sum(S) == mu * N
        va = sum((s - mu) ** 2 for s in S) / N
        assert va <= Fr(2, 1 << l) * ezvar <= Fr(2, 1 << l) * var
        bad = sum(1 for s in S if abs(s - mu) >= Fr(1, 6))
        assert bad * (1 << l) <= 18 * N
        if ezvar > 0: worst = max(worst, va / (Fr(2, 1 << l) * ezvar))
        nf += 1
    tot_f += nf
    # E
    blk = ""
    if k >= 3:
        cut = 5 * K // 8
        for beta in range(1 << (l + 1)):
            A = [a for a in range(N) if a >> (n - l - 1) == beta]
            R = {(z, H[z][a]) for z in range(cut) for a in A}
            assert Fr(len(R), cells) <= Fr(5, 16)
            for a in A:
                assert Fr(sum(1 for z in range(K) if (z, H[z][a]) in R), K) == Fr(5, 8)
                assert Fr(sum(1 for z in range(K) if (z, H[z][a]) not in R), K) == Fr(3, 8)
            assert Fr(cells - len(R), cells) >= Fr(11, 16)
            tot_blk += 1
        blk = f", {1 << (l + 1)} block attacks ok"
    print(f"k={k} j={j} l={l} n={n}: max fiber {mx} <= {2 << (k - l)}; {nf} rows ({mode}), "
          f"variance and 18*2^-l ok, largest Var ratio {float(worst):.3f}{blk}")
print(f"TOTAL: {len(PARAMS)} parameter sets, {tot_fib} advice frequencies, {tot_f} Boolean rows, "
      f"{tot_blk} block attacks")
# the counting step: p - (L - 1) = n + ceil(h/2)
from math import ceil, log2
for n in range(4, 200000):
    h = (n - 1).bit_length(); p = n + h; Lr = h // 2 + 1
    assert p - (Lr - 1) == n + (h + 1) // 2
print("p - (L-1) = n + ceil(h/2) for 4 <= n < 200000")
