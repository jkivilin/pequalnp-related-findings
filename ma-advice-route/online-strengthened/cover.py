#!/usr/bin/env python3
"""Exact small-model checks for project 141.

C1.  The bits-only cover.  m rows, J = 4*kappa candidate blocks, every row has at most kappa
     dead blocks (blocks with no accepted word).  Round i asks, for j = 0, 1, ..., the yes/no
     question "at least ceil(m (1 - 2^-i)) rows have a live block among j_1, ..., j_(i-1), j" and
     keeps the first j answered yes.  Checked: a yes always exists, and after ceil(log2 m) + 1
     rounds every row has a live chosen block.  Dead sets: random, and adversarial against
     the order of the questions (each row dead on its first kappa blocks in a rotated order,
     and "all rows dead on the same kappa blocks").
C2.  The parameter arithmetic of posts 20337534 / 20337541 with exact integers:
     B/sigma for the solver's search capacity sigma = 2^(2s + q - c log n);
     the solver-touch count 2^(w + 2s + q + 1) against B/2 per row, giving 2^(w - h - 3) rows;
     the preprocessing-touch count n * 2^(3 n^3) against 2^w for w = 3 n^3 + 10 ceil(log2 n).
C3.  The number of rows served: programs * groups per program * rows per group for the
     bits-only cover, as a power of two minus logarithmic terms."""
import random
from math import ceil, log2

def cover(m, J, dead, order=None):
    chosen = []; covered = [False] * m; queries = 0
    rounds = ceil(log2(m)) + 1
    for i in range(1, rounds + 1):
        need = ceil(m * (1 - 2.0 ** -i))
        found = False
        for j in (order or range(J)):
            queries += 1
            cnt = sum(1 for u in range(m) if covered[u] or j not in dead[u])
            if cnt >= need:
                chosen.append(j)
                for u in range(m):
                    if j not in dead[u]: covered[u] = True
                found = True; break
        assert found, "no block reaches the threshold"
    return all(covered), queries, len(chosen)

print("C1")
random.seed(1)
for m, kappa in ((64, 4), (256, 8), (1024, 16)):
    J = 4 * kappa; worst = 0
    for trial in range(30):
        kind = trial % 3
        if kind == 0: dead = [set(random.sample(range(J), kappa)) for _ in range(m)]
        elif kind == 1: dead = [set((u + t) % J for t in range(kappa)) for u in range(m)]
        else: dead = [set(range(kappa)) for _ in range(m)]
        ok, q, t = cover(m, J, dead)
        assert ok; worst = max(worst, q)
    print(f"  m = {m}, kappa = {kappa}, J = {J}: all rows covered in {ceil(log2(m)) + 1} rounds in 30 runs "
          f"(random, rotated and common dead sets); most questions used {worst} (at most J * rounds = {J * (ceil(log2(m)) + 1)})")

print("C2")
for n in (16, 64, 256):
    s = n * n; r = n ** 6; h = ceil(log2(n)); q = r - 6 * s - h - 6
    logB = r - 4 * s
    c = 3                                              # sigma = 2^(2s + q - c*h): program bits, feedback bits, scan
    log_sigma = 2 * s + q - c * h
    w = 3 * n ** 3 + 10 * h
    solver_rows = (w + 2 * s + q + 1 + 1) - (logB - 1)   # log2 of (2 * touches / (B/2))
    print(f"  n = {n}: log2(B/sigma) = {logB - log_sigma} = (c+1) h + 6 with h = {h}; rows lost to solver touches <= 2^(w - h - {w - h - solver_rows}); "
          f"preprocessing touches / 2^w = 2^({h} + 3n^3 - w) = 2^{h + 3 * n ** 3 - w}")
    assert logB - log_sigma == (c + 1) * h + 6 and solver_rows == w - h - 3

print("C3")
for n in (16, 64, 256):
    h = ceil(log2(n)); n3 = n ** 3; r = n ** 6
    kappa_log = 4 * h + 6; J_log = kappa_log + 2
    rows_per_group = n3 - ceil(log2(r + n3))            # m = 2^(n^3) / (r + n^3)
    rounds_log = ceil(log2(n3 + 1))
    groups_log = n3 - J_log - rounds_log                # 2^(n^3) steps / (J * rounds) questions per group
    total = (n3 + 1) + groups_log + rows_per_group
    print(f"  n = {n}: rows served = 2^(3 n^3 - {3 * n3 - total}); 3 n^3 - that = {3 * n3 - total} = O(log n) (log2 n = {h})")

print("C4  (sparse-row variant: a maximum-coverage list can miss a dense row)")
import itertools
W = 16; ntape = 2
dense = [set(range(W)) - {0, 1}]                       # one dense row, rejected words {0, 1}
decoys = [{0}] * 3 + [{1}] * 3                         # sparse rows accepting a single word
rows = dense + decoys
best = max((sum(1 for a in rows if a & set(L)), L) for L in itertools.combinations(range(W), ntape))
hits_dense = bool(dense[0] & set(best[1]))
alt = max(sum(1 for a in rows if a & set(L)) for L in itertools.combinations(range(W), ntape) if dense[0] & set(L))
print(f"  best list {best[1]} hits {best[0]} of {len(rows)} rows and misses the dense row: {not hits_dense}; "
      f"the best list that hits the dense row reaches only {alt}")
assert not hits_dense and alt < best[0]

print("C5  (greedy union coverage: dense rows still unhit after T rounds are at most m/T)")
random.seed(5)
def greedy(rows, W, ntape, T):
    hit = set(); lists = []; gains = []
    for _ in range(T):
        best = (-1, None)
        for L in itertools.combinations(range(W), ntape):
            g = sum(1 for i, a in enumerate(rows) if i not in hit and a & set(L))
            if g > best[0]: best = (g, L)
        gains.append(best[0]); lists.append(best[1])
        hit |= {i for i, a in enumerate(rows) if a & set(best[1])}
    return hit, gains
for trial in range(12):
    W = 32; ntape = 2; nd = random.randint(3, 8)
    Z = set(random.sample(range(W), 4))                # common rejected words of the dense rows
    dense = [set(range(W)) - Z - set(random.sample(range(W), 1)) for _ in range(nd)]
    types = random.sample(sorted(Z), random.randint(2, 4))
    decoys = [{z} for z in types for _ in range(nd + random.randint(1, 3))]
    rows = dense + decoys; m = len(rows)
    for T in (1, 2, 3, 4):
        hit, gains = greedy(rows, W, ntape, T)
        unhit = sum(1 for i in range(nd) if i not in hit)
        assert unhit <= m / T + 1e-9
print("  12 instances with decoy rows inside the dense rows' common rejected set: bound holds for T = 1..4")
