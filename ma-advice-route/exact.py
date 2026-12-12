#!/usr/bin/env python3
"""Project 163: arithmetic and a small exact check for post 20341393.

X1  Scaling: degree k just above 32 n^4 ln M (delta = n^-2, M = 64 r, r = n^(7c)); the product
    program k (n + 1) + log2 M against N = n^7; trials: exp(-200 n^2) against delta/4;
    gap 3/n^2; atoms n^-6/(1 - 3/n^2) against 2 n^-6.
X2  Sampling: b = ceil((n+2)/2); 2^(n+1) ((1 + 3/n^2)/2)^(2b) against (1/2) exp(3(n+3)/n^2) and 1;
    repeats (2b)^2 2 n^-6.
X3  Generic bound: for m = 2b, block size s = floor(n/(K log2 n)), p just above n^(c+6):
    list size 2^s ceil(2 s log2(2p)); index bits per block; total bits against
    m + O(log^2 n); regeneration exponent s log2(2p) against n.
X4  The greedy covering, exactly, on a small case (p = 7, s = 2 and p = 6, s = 3): functions
    chosen bit by bit to maximise the conditional expected number of newly covered
    requirements; the number of functions needed against 2^s ceil(2 s log2(2p)).
X5  Arbitrary labels: 2^(n+1) 2^(-2b) <= 1/2."""
import itertools, math
from fractions import Fraction as Fr
print("X1")
for c in (1, 3):
    for n in (10, 30, 100, 1000):
        r = n ** (7 * c); M = 64 * r; k = math.ceil(32 * n ** 4 * math.log(M)); k += (k % 2 == 0)
        ok = k * (n + 1) + math.log2(M) <= n ** 7
        print(f"  c = {c}, n = {n}: k = {k:.3e}; program bits {k * (n + 1):.3e} <= N = n^7 = {n ** 7:.3e}: {ok}; atoms {n ** -6.0 / (1 - 3 / n ** 2):.2e} <= 2 n^-6 = {2 * n ** -6.0:.2e}")
print(f"  trials: ln of the comparison error = -200 n^2, far below ln(delta/4) = -2 ln n - ln 4")
print("X2")
for n in (5, 6, 7, 10, 11, 100, 1001, 10 ** 6):
    b = (n + 3) // 2; lg = (n + 1) * math.log(2) + 2 * b * (math.log1p(3 / n ** 2) - math.log(2))
    bound = 0.5 * math.exp(3 * (n + 3) / n ** 2)
    print(f"  n = {n}: 2b = {2 * b}; sum over programs <= {math.exp(lg):.4f} <= (1/2) exp(3(n+3)/n^2) = {bound:.4f} < 1: {bound < 1}; repeats <= {(2 * b) ** 2 * 2 * n ** -6.0:.1e}")
print("X3")
for c, K in ((1, 16), (3, 32)):
    for n in (10 ** 3, 10 ** 6):
        m = 2 * ((n + 3) // 2); s = n // int(K * math.log2(n)); p = n ** (c + 6) + 1
        blocks = math.ceil(m / s); lst = s + math.log2(math.ceil(2 * s * math.log2(2 * p)))
        total = blocks * math.ceil(lst) + blocks * 2 * math.ceil(math.log2(p)) + 3 * math.ceil(math.log2(p))
        print(f"  c = {c}, K = {K}, n = {n:.0e}: m = {m}, s = {s}, {blocks} blocks; index bits per block {lst:.1f}; total {total} = m + {total - m} "
              f"(log2^2 n = {math.log2(n) ** 2:.0f}); regeneration exponent s log2(2p) = {s * math.log2(2 * p):.3e} <= n: {s * math.log2(2 * p) <= n}")
print("X4")
def greedy(p, s):
    reqs = {(S, lab) for S in itertools.combinations(range(p), s) for lab in itertools.product((0, 1), repeat=s)}
    count = 0
    while reqs:
        f = []
        for pos in range(p):
            best = None
            for bit in (0, 1):
                g = f + [bit]; exp = Fr(0)
                for S, lab in reqs:
                    okk = True; free = 0
                    for x, l in zip(S, lab):
                        if x < len(g):
                            if g[x] != l: okk = False; break
                        else: free += 1
                    if okk: exp += Fr(1, 2 ** free)
                if best is None or exp > best[0]: best = (exp, bit)
            f.append(best[1])
        cov = {(S, lab) for S, lab in reqs if all(f[x] == l for x, l in zip(S, lab))}
        assert len(cov) * 2 ** s >= len(reqs)
        reqs -= cov; count += 1
    return count
for p, s in ((7, 2), (6, 3)):
    need = greedy(p, s); bound = 2 ** s * math.ceil(2 * s * math.log2(2 * p))
    print(f"  p = {p}, s = {s}: {math.comb(p, s) * 2 ** s} requirements; every chosen function covers at least a 2^-s fraction of the rest; functions used {need} <= {bound}")
print("X5")
for n in (10, 11): print(f"  n = {n}: 2^(n+1-2b) = {2.0 ** (n + 1 - 2 * ((n + 3) // 2))} <= 1/2")
