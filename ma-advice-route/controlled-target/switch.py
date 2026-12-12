#!/usr/bin/env python3
"""Exact small checks for project 144 (switching before the layout).

W1.  Base hybrid: with independent uniform vectors, output_i = mask_i XOR vector[label_i][i] is
     exactly uniform for every fixed labels and masks.  Exhaustive tiny case.
W2.  The restriction seen by one bucket: with uniform labels (d digits over [Q]) and masks
     and all other vectors frozen arbitrarily, (set of live coordinates, values of the dead
     ones) is distributed as: each coordinate live with probability Q^-d, otherwise a fair
     bit, all independent, and digit by digit this is d rounds of density 1/Q.  Exhaustive
     for N = 3, Q = 2, d = 2 and random frozen vectors.
W3.  Columns: labels are polynomials of degree < l over GF(Q); a product of at most t other
     outputs misses a whole current control column when there are t*(l-1) + 1 columns (so
     also with t*l + 1).  Exhaustive for Q = 8, l = 2, t = 2 (j = 3 and j = 5 evaluation points).
W4.  Parameters: l = ceil((log2 N)^(1/3)), t = C l, Q = 2^(l^2), j = t l + 1: the switching bound
     (5 t / Q)^t against N^-(A+3); j <= Q; and the seed exponent against log2 N."""
import itertools, random
from fractions import Fraction as Fr
from math import ceil, log2

print("W1")
N = 3; buckets = 2
for lab in itertools.product(range(buckets), repeat=N):
    for mask in itertools.product((0, 1), repeat=N):
        cnt = {}
        for vecs in itertools.product(itertools.product((0, 1), repeat=N), repeat=buckets):
            out = tuple(mask[i] ^ vecs[lab[i]][i] for i in range(N))
            cnt[out] = cnt.get(out, 0) + 1
        assert len(cnt) == 2 ** N and len(set(cnt.values())) == 1
print(f"  N = {N}, {buckets} buckets: output exactly uniform for each of the {buckets ** N * 2 ** N} fixed (labels, masks)")

print("W2")
random.seed(1); N, Q, d = 3, 2, 2
labels_all = list(itertools.product(range(Q), repeat=d))
beta = (1, 0)
for trial in range(5):
    Wt = {b: [random.randrange(2) for _ in range(N)] for b in labels_all}
    dist = {}
    for lab in itertools.product(labels_all, repeat=N):
        for mask in itertools.product((0, 1), repeat=N):
            key = tuple("live" if lab[i] == beta else mask[i] ^ Wt[lab[i]][i] for i in range(N))
            dist[key] = dist.get(key, 0) + 1
    total = (len(labels_all) * 2) ** N
    p = Fr(1, Q ** d)
    for key, c in dist.items():
        want = Fr(1)
        for v in key: want *= p if v == "live" else (1 - p) / 2
        assert Fr(c, total) == want
    # round structure: dies in round 1 iff first digit differs
    r1 = sum(1 for lab in labels_all if lab[0] == beta[0]); assert Fr(r1, len(labels_all)) == Fr(1, Q)
print(f"  N = {N}, Q = {Q}, d = {d}, five random frozen tables: (live set, dead values) is exactly the product law with density Q^-d and fair bits")

print("W3")
def gmul(a, b, mod=0b1011, m=3):
    r = 0
    for i in range(m):
        if (b >> i) & 1: r ^= a << i
    for i in range(2 * m - 2, m - 1, -1):
        if (r >> i) & 1: r ^= mod << (i - m)
    return r
Qf, l, t = 8, 2, 2
polys = list(itertools.product(range(Qf), repeat=l))
ev = lambda g, x: g[0] ^ gmul(g[1], x)
for j in (t * (l - 1) + 1, t * l + 1):
    pts = list(range(j)); bad = 0; tested = 0
    for g in polys:
        others = [h for h in polys if h != g]
        for hs in itertools.combinations(others, t):
            tested += 1
            if not any(all(ev(h, x) != ev(g, x) for h in hs) for x in pts): bad += 1
    print(f"  Q = {Qf}, l = {l}, t = {t}, j = {j} columns: {tested} choices of (current, {t} others); without a common differing column: {bad}")
    assert bad == 0
j = t * (l - 1); pts = list(range(j)); bad = 0
for g in polys[:8]:
    others = [h for h in polys if h != g]
    for hs in itertools.combinations(others, t):
        if not any(all(ev(h, x) != ev(g, x) for h in hs) for x in pts): bad += 1
print(f"  with only j = {j} columns such choices exist: {bad > 0}")

print("W4")
for logN in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 9):
    for C, dlev, A in ((8, 3, 2),):
        l = ceil(logN ** (1 / 3)); t = C * l; j = t * l + 1
        sw = t * (log2(5 * t) - l * l)                       # log2 of (5 t / Q)^t
        seed_exp = j + l * l + dlev * l * l                    # 2^j blocks factor, Q per array, Q^d vectors (polylog factors dropped)
        print(f"  log2 N = {logN}: l = {l}, t = {t}, log2 Q = {l * l}, j = {j} ({'<= Q' if j <= 2 ** (l * l) else '> Q'}); "
              f"log2 switching failure = {sw:.0f} (needed <= {-(A + 3) * logN}): {'ok' if sw <= -(A + 3) * logN else 'NOT ok'}; "
              f"seed exponent about {seed_exp} vs log2 N = {logN}: {'shorter' if seed_exp < logN else 'NOT shorter than N'}")
