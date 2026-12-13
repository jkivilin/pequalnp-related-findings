#!/usr/bin/env python3
"""Project 258: toy checks for "union of low-sign-rank pieces" representations (self-contained).

 E1  Hadamard: over {0,1}^n x {0,1}^n the matrix [<x,p> odd] is the union of the level sets [<x,p> = e], e odd, and each
     level set is the sign pattern of the real matrix 1/2 - (<x,p> - e)^2 of rank <= C(n,2) + n + 1 (numerical rank, n = 6, 8).
     So a matrix of sign-rank >= 2^(n/2) is a union of <= n/2 + 1 one-sided pieces of sign-rank O(n^2).
 E2  The Minsky-Papert curve: c_i(t) = (t - (2i-1))^2, t = 0..2m.  At odd t some c_i = 0; at even t all c_i >= 1.
     A polynomial piece Q of degree q in (c_1..c_m) with Q <= 0 at the odd points is positive at <= q + 1 even points
     (checked by LP feasibility for small m, q: the largest number of even points a piece can contain).
 E3  Covering the grid [1,b]^m (all c_i >= 1) by sets {Q > 0}, Q of degree q with Q <= 0 at every grid point having a
     zero coordinate: a greedy cover (LP feasibility per step) for small m, b, q: number of pieces found (an upper
     bound on the minimum, not the minimum), against (m+1)/(q+1)."""
import itertools, random
import numpy as np
from scipy.optimize import linprog
random.seed(258); np.random.seed(258)
# ---------- E1
for n in (6, 8):
    N = 1 << n; bits = ((np.arange(N)[:, None] >> np.arange(n)[None, :]) & 1).astype(float); ip = bits @ bits.T; had = (ip % 2 == 1); union = np.zeros_like(had); rks = []
    for e in range(1, n + 1, 2):
        R = 0.5 - (ip - e) ** 2; piece = R > 0; assert (piece == (ip == e)).all() and not (piece & ~had).any(); union |= piece; rks.append(np.linalg.matrix_rank(R))
    print(f"E1: n = {n}: [<x,p> odd] = union of {len(rks)} level-set pieces: {bool((union == had).all())}; numerical ranks of the realising matrices {rks} (bound C(n,2)+n+1 = {n * (n - 1) // 2 + n + 1}); Forster bound for the whole matrix 2^(n/2) = {2 ** (n // 2)}")
# ---------- helpers
def monos(m, q): return [e for e in itertools.product(range(q + 1), repeat=m) if sum(e) <= q]
def feat(pt, M): return [np.prod([pt[i] ** e[i] for i in range(len(pt))]) for e in M]
def feasible(pos, neg, M, scale):
    if not pos: return True
    A = []; b = []
    for u in pos: A.append([-v / scale_u for v, scale_u in zip(feat(u, M), scale)]); b.append(-1.0)
    for z in neg: A.append([v / s for v, s in zip(feat(z, M), scale)]); b.append(0.0)
    res = linprog(np.zeros(len(M)), A_ub=np.array(A), b_ub=np.array(b), bounds=(None, None), method="highs")
    return res.status == 0
# ---------- E2
print("E2: largest number of even points of the Minsky-Papert curve inside one degree-q piece (LP, all subsets):")
for m, q in ((3, 1), (3, 2), (4, 1), (4, 2), (5, 2), (5, 3)):
    pts = {t: tuple((t - (2 * i - 1)) ** 2 for i in range(1, m + 1)) for t in range(2 * m + 1)}; M = monos(m, q); scale = [max(abs(v) for v in col) + 1 for col in zip(*[feat(pts[t], M) for t in pts])]
    odd = [pts[t] for t in range(1, 2 * m, 2)]; even = [pts[t] for t in range(0, 2 * m + 1, 2)]; best = 0
    for r in range(len(even), 0, -1):
        if any(feasible(list(S), odd, M, scale) for S in itertools.combinations(even, r)): best = r; break
    print(f"    m = {m}, q = {q}: {best} of {m + 1} even points (bound q + 1 = {q + 1}); so at least {-(-(m + 1) // best)} pieces")
    assert best <= q + 1
# ---------- E3
print("E3: greedy covers of [1,b]^m by degree-q pieces avoiding every grid point with a zero coordinate:")
for (m, b, q) in ((2, 6, 1), (2, 6, 2), (3, 4, 2), (3, 6, 2), (3, 8, 2), (4, 3, 2), (4, 4, 2), (4, 4, 3), (5, 3, 2)):
    grid = list(itertools.product(range(b + 1), repeat=m)); inside = [g for g in grid if min(g) >= 1]; faces = [g for g in grid if min(g) == 0]; M = monos(m, q)
    scale = [max(abs(v) for v in col) + 1 for col in zip(*[feat(g, M) for g in grid])]
    unc = set(inside); pieces = 0; impossible = 0
    while unc:
        seed = min(unc, key=lambda g: (sum(g), g))
        if not feasible([seed], faces, M, scale): impossible += 1; unc.discard(seed); continue
        S = [seed]
        for g in sorted(unc - {seed}, key=lambda g: sum((a - c) ** 2 for a, c in zip(g, seed))):
            if feasible(S + [g], faces, M, scale): S.append(g)
        # the piece may also contain other points; recompute by taking everything feasible to add from all inside points is skipped (greedy on uncovered only)
        unc -= set(S); pieces += 1
    print(f"    m = {m}, b = {b}, q = {q}: {len(inside)} points; greedy cover with {pieces} pieces" + (f"; {impossible} points cannot be covered by any degree-{q} piece" if impossible else "") + f"; curve bound (m+1)/(q+1) = {(m + 1) / (q + 1):.2f}", flush=True)
