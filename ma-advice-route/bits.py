#!/usr/bin/env python3
"""Project 204 (post 20348511): checks of the simultaneous programming step and of the parameter order.

G1  Abstract runs.  J pairs, each with x and y positions; K segments; two runs R1, R2 with read sets per segment; two
    inputs differing on some pairs.  Hypotheses: disjoint lists P_j; each run reads the changed x positions of pair j
    only inside P_j; R2 reads no changed y position inside P = union of the P_j.  Then for EVERY subset T of the
    differing pairs the hybrid (R2 on the P_j with j in T, R1 elsewhere) on the input (x2 on T, x1 elsewhere, y1) is
    consistent: in each segment the source run reads only positions where its own input equals the hybrid input.
    Also: with overlapping lists, or without the y condition, the conclusion fails in some cases.
G2  The inner list: 2q exp(-m eta^2/2) < 1 for m = ceil(16 b / eta^2); r = Theta(N eta^3).
G3  The exponent order: c0, the thresholds for F and C, and the quantities that must tend to 0, for sample (B, d, e, D).
G4  The constants of the disjoint-control step."""
import itertools, random
from math import log, log2, ceil, exp
random.seed(204)

print("G1")
def trial(break_disjoint=False, break_y=False):
    J = random.randint(2, 5); K = random.randint(2 * J, 4 * J); nx = ny = 6
    segs = list(range(K)); random.shuffle(segs); P = []; pos = 0
    for j in range(J):
        sz = random.randint(0, 2); P.append(set(segs[pos:pos + sz])); pos += sz
    if break_disjoint and J >= 2:
        a, b = random.sample(range(J), 2); P[b] = P[b] | (P[a] or {segs[0]}); P[a] = P[a] or {segs[0]}
    allP = set().union(*P)
    diff = [j for j in range(J) if random.random() < 0.7]
    chx = {j: set(random.sample(range(nx), random.randint(1, 3))) if j in diff else set() for j in range(J)}
    chy = {j: set(random.sample(range(ny), random.randint(0, 3))) if j in diff else set() for j in range(J)}
    x1 = {(j, p): random.randint(0, 1) for j in range(J) for p in range(nx)}; y1 = {(j, p): random.randint(0, 1) for j in range(J) for p in range(ny)}
    x2 = {k_: v ^ (k_[1] in chx[k_[0]]) for k_, v in x1.items()}; y2 = {k_: v ^ (k_[1] in chy[k_[0]]) for k_, v in y1.items()}
    def make_run(second):
        reads = []
        for sg in range(K):
            rd = set()
            for _ in range(random.randint(2, 8)):
                side = random.choice("xy"); j = random.randrange(J); p = random.randrange(nx)
                if side == "x" and p in chx[j] and sg not in P[j]: continue          # changed x only inside its own list
                if side == "y" and second and not break_y and p in chy[j] and sg in allP: continue
                rd.add((side, j, p))
            reads.append(rd)
        return reads
    R1 = make_run(False); R2 = make_run(True); bad = 0
    for bits in itertools.product((0, 1), repeat=len(diff)):
        T = {j for j, b_ in zip(diff, bits) if b_}; PT = set().union(*[P[j] for j in T]) if T else set()
        hx = {k_: (x2 if k_[0] in T else x1)[k_] for k_ in x1}; hy = y1
        for sg in range(K):
            src_reads, sx, sy = (R2[sg], x2, y2) if sg in PT else (R1[sg], x1, y1)
            for side, j, p in src_reads:
                if (hx if side == "x" else hy)[(j, p)] != (sx if side == "x" else sy)[(j, p)]: bad += 1
    return bad
ok = sum(trial() == 0 for _ in range(3000)); f1 = sum(trial(break_disjoint=True) > 0 for _ in range(3000)); f2 = sum(trial(break_y=True) > 0 for _ in range(3000))
assert ok == 3000
print(f"  3000 random instances under the hypotheses: every subset T of the differing pairs gives a consistent hybrid ({ok} of 3000)")
print(f"  controls: with overlapping lists the hybrid is inconsistent in {f1} of 3000 instances; without the y condition in {f2} of 3000")

print("G2")
for b, eta in ((20, 0.1), (40, 0.01), (64, 0.001)):
    m = ceil(16 * b / eta ** 2); q = 2.0 ** b; lhs = log2(2 * q) - (m * eta ** 2 / 2) / log(2); r = b * int(q * eta); N = q * m
    print(f"  b = {b}, eta = {eta}: m = {m}; log2(2q exp(-m eta^2/2)) = {lhs:.1f} < 0; r/(N eta^3) = {r / (N * eta ** 3):.4f} (= 1/16)")

print("G3")
for (B, d, e, D) in ((1, 1, 1, 2), (2, 1, 1, 3), (2, 3, 2, 4)):
    expJ = 2 * B; expK = 6 * B; c0 = e * (D - 1) + expJ + expK             # rho = u^-(D-2) * eps/(K k), eps = 1/(100J), k = O(u), u = n^e
    F1 = c0 + expJ; F2 = 2000 * d * expK; F3 = expJ; F = max(F1, F2, F3) + 1; C = 3 * F + expK - expJ + 1
    print(f"  B={B}, d={d}, e={e}, D={D}: J = n^{expJ}, K = n^{expK}, W/N = n^-{c0} (no F, no a); F > max(c0 + 2B = {F1} [W eta^2 >> Jr], 2000d*6B = {F2} [(K+1)^(2000d) eta -> 0], 2B = {F3} [J eta -> 0]); take F = {F}; then C > 3F + 4B = {3 * F + 4 * B} [K L/n^C = o(Jr)]; a enters only through q (thresholds q eta >= 1, W/J^2 >> log K, r >> log n)")

print("G4")
print(f"  lists per segment <= (2W/J^2)/.49 = {2 / 0.49:.2f} W/J^2 <= 5W/J^2; total length <= 5W/J^2 * 4dJ^3 = 20 d J W; lists longer than 2000d: <= {20 / 2000:.2f} J W; regions losing > .2W: <= {0.01 / 0.2:.2f} J (+o(J)), so >= .94J remain")
print(f"  ball count: .94 Jr - o(Jr) > J + .87 Jr; .87J >= .8J columns of G span")
