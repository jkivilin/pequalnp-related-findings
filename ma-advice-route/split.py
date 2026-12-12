#!/usr/bin/env python3
"""Project 198 (post 20347710): toy exact checks of the transition from seed fibres to frozen rectangles
and of the rank upper control.  Tape = (s, z) with d seed bits and 2w - d further bits; U(s, z) = 1 iff F_s has
full rank and F_s z lies in H.  Toy sizes: w = 6 (tapes of 12 bits), d = 2, t = 4, H = {0, 1, 2, 4, 8, 15}; the F_s are random linear
maps (not an extractor: goodness of a seed for a split is tested directly, which is all the transition uses).

P1  For random invertible affine changes (s, z) = affine(x, y): C is injective on ker A and D on ker B; freezing
    Ax and By partitions the 64 x 64 matrix into equal rectangles; every seed gets the same number of
    rectangles; inside a rectangle z ranges over a translate of C(ker A) + D(ker B) and s is constant.
P2  In a rectangle whose seed is good (both restricted maps onto F_2^t): U has density exactly p, uniform row
    and column sums, and U/p - J has operator norm equal to the largest nontrivial character bias of H.
    In a rectangle with a bad but full-rank seed the density can differ from p (examples counted).
P3  For random Boolean matrices G of rank <= R on good rectangles: <U/p, G> <= q + lambda sqrt(R q).
P4  Uniform probes: each full-rank seed carries the same number of points of U.
P5  The rank upper control: E'(s, z) = [F_s full rank and the first j bits of F_s z lie in the projection of H]
    has at most 2^(d+j) distinct rows in the original split (s inside the first half), hence rank <= 2^(d+j).
P6  The set H from (b, ab, a^2 b, ...) with the replacement at b = 0: size 2^(2h) and largest nontrivial bias,
    against (words - 1)/2^h + 2^(1-h)."""
import itertools, random, sys
import numpy as np
sys.path.insert(0, ".")
from lemma_core import GF, reduce_basis
random.seed(198); np.random.seed(198)
par = lambda x: bin(x).count("1") & 1
def rand_invertible(n):
    while True:
        rows = [random.getrandbits(n) for _ in range(n)]
        if len(reduce_basis(rows)) == n: return rows
def apply(rows, v): return sum(par(r & v) << i for i, r in enumerate(rows))
w, d, t = 6, 2, 4; nz = 2 * w - d
def rand_full(tt, nn):
    while True:
        rows = [random.getrandbits(nn) for _ in range(tt)]
        if len(reduce_basis(rows)) == tt: return rows
Fs = [rand_full(t, nz) for _ in range(1 << d)]; Fs[3] = [Fs[3][0], Fs[3][1], Fs[3][0] ^ Fs[3][1]]     # one deficient seed
full = [len(reduce_basis(F)) == t for F in Fs]
Hset = {0, 1, 2, 4, 8, 15}; p = len(Hset) / (1 << t)
lamH = max(abs(sum(1 - 2 * par(c & v) for v in Hset)) / len(Hset) for c in range(1, 1 << t))
def U(tape):
    s = tape & ((1 << d) - 1); z = tape >> d
    return int(full[s] and apply(Fs[s], z) in Hset)

print("P1, P2, P3")
good_rect = bad_rect = 0; devs = 0; maxnorm = 0.0; ineq = 0; seeds_equal = 0
for trial in range(40):
    T = rand_invertible(2 * w); c0 = random.getrandbits(2 * w)
    tape = lambda x, y: apply(T, x | (y << w)) ^ c0               # x = first half of the new coordinates, y = second half
    A = lambda x: tape(x, 0) & ((1 << d) - 1) ^ (c0 & ((1 << d) - 1)); B = lambda y: tape(0, y) & ((1 << d) - 1) ^ (c0 & ((1 << d) - 1))
    kerA = [x for x in range(1 << w) if A(x) == 0]; kerB = [y for y in range(1 << w) if B(y) == 0]
    assert len(kerA) >= 1 << (w - d) and len(kerB) >= 1 << (w - d)
    Cimg = {(tape(x, 0) ^ c0) >> d for x in kerA}; Dimg = {(tape(0, y) ^ c0) >> d for y in kerB}
    assert len(Cimg) == len(kerA) and len(Dimg) == len(kerB)     # C injective on ker A, D injective on ker B
    rects = {}
    for x in range(1 << w):
        for y in range(1 << w): rects.setdefault((A(x), B(y)), []).append((x, y))
    sizes = {len(v) for v in rects.values()}; assert len(sizes) == 1
    per_seed = {}
    for (al, be), cells in rects.items():
        ss = {tape(x, y) & ((1 << d) - 1) for x, y in cells}; assert len(ss) == 1
        per_seed[next(iter(ss))] = per_seed.get(next(iter(ss)), 0) + 1
        zs = {tape(x, y) >> d for x, y in cells}; z1 = next(iter(zs)); direction = {a ^ b for a in Cimg for b in Dimg}
        assert zs == {z1 ^ v for v in direction}
    assert len(per_seed) == 1 << d and len(set(per_seed.values())) == 1; seeds_equal += 1
    for (al, be), cells in list(rects.items())[:6]:
        xs = sorted({x for x, y in cells}); ys = sorted({y for x, y in cells}); s = tape(xs[0], ys[0]) & ((1 << d) - 1)
        Lim = {apply(Fs[s], (tape(x, 0) ^ c0) >> d) for x in kerA}; Nim = {apply(Fs[s], (tape(0, y) ^ c0) >> d) for y in kerB}
        Mx = np.array([[U(tape(x, y)) for y in ys] for x in xs], dtype=float)
        if len(Lim) == 1 << t and len(Nim) == 1 << t:
            good_rect += 1; assert abs(Mx.mean() - p) < 1e-12
            assert np.allclose(Mx.mean(axis=0), p) and np.allclose(Mx.mean(axis=1), p)
            K = Mx / p - 1; nrm = np.linalg.norm(K, 2) / np.sqrt(len(xs) * len(ys)); assert nrm <= lamH + 1e-9; maxnorm = max(maxnorm, nrm)
            for _ in range(5):
                Rk = random.randint(1, 3); G = np.zeros_like(Mx)
                for _ in range(Rk): G = np.maximum(G, np.outer(np.random.rand(len(xs)) < 0.3, np.random.rand(len(ys)) < 0.3))
                q = G.mean(); lhs = (Mx * G).mean() / p; assert lhs <= q + lamH * np.sqrt(np.linalg.matrix_rank(G) * q) + 1e-9; ineq += 1
        else:
            bad_rect += 1; devs += abs(Mx.mean() - p) > 1e-12
print(f"  40 random affine splits: C, D injective on the kernels; equal rectangles; every seed has the same number of rectangles ({seeds_equal} splits); z-sets are translates of C(ker A) + D(ker B)")
print(f"  {good_rect} good rectangles: density exactly p = {p}, uniform row and column sums, operator norm of U/p - J at most the largest bias of H = {lamH} (largest seen {maxnorm:.4f}); {ineq} low-rank Boolean G satisfy <U/p, G> <= q + lambda sqrt(R q)")
print(f"  {bad_rect} bad rectangles examined: the density differs from p in {devs} of them")

print("P4")
cnt = [sum(U(s | (z << d)) for z in range(1 << nz)) for s in range(1 << d)]
assert all(c == (len(Hset) << (nz - t) if full[s] else 0) for s, c in enumerate(cnt))
print(f"  points of U per seed: {cnt} (equal for full-rank seeds, 0 for the deficient one)")

print("P5")
for j in (2, 3):
    Hj = {v & ((1 << j) - 1) for v in Hset}
    Ep = lambda tape: int(full[tape & 3] and (apply(Fs[tape & 3], tape >> d) & ((1 << j) - 1)) in Hj)
    Mx = np.array([[Ep(x | (y << w)) for y in range(1 << w)] for x in range(1 << w)], dtype=float)       # original split: s is the low bits of x
    rows = {tuple(r) for r in Mx}; rk = np.linalg.matrix_rank(Mx)
    assert len(rows) <= 1 << (d + j) and rk <= 1 << (d + j) and all(Ep(tp) >= U(tp) for tp in range(1 << (2 * w)))
    print(f"  j = {j}: E' contains U; {len(rows)} distinct rows and rank {rk} in the original split (bound 2^(d+j) = {1 << (d + j)}); density {Mx.mean():.3f} against |H_j|/2^j = {len(Hj) / (1 << j):.3f}")

print("P6")
for h in (3, 4, 5):
    F = GF(h); words = 3; tt = words * h - 1                      # truncate the last word by one bit
    pts = set()
    for a in range(1 << h):
        for b in range(1 << h):
            ws = [b]; cur = b
            for _ in range(words - 1): cur = F.mul(cur, a); ws.append(cur)
            if b == 0: ws[1] = a
            pts.add(sum(x << (h * i) for i, x in enumerate(ws)) & ((1 << tt) - 1))
    assert len(pts) == 1 << (2 * h)
    arr = np.zeros(1 << tt); arr[list(pts)] = 1; hh = 1; a2 = arr.copy()
    while hh < len(a2):
        a2 = a2.reshape(-1, 2, hh); a2 = np.stack((a2[:, 0, :] + a2[:, 1, :], a2[:, 0, :] - a2[:, 1, :]), axis=1).reshape(-1); hh *= 2
    lam = np.abs(a2[1:]).max() / len(pts)
    assert lam <= (words - 1) / 2 ** h + 2 ** (1 - h) + 1e-12
    print(f"  h = {h}, {words} words truncated to {tt} bits: |H| = 2^{2 * h}; largest nontrivial bias {lam:.4f} <= (words-1)/2^h + 2^(1-h) = {(words - 1) / 2 ** h + 2 ** (1 - h):.4f}")
