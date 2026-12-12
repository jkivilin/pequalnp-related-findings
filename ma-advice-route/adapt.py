#!/usr/bin/env python3
"""Project 189, part B (post 20346548): exact small checks, a scaled simulation, and the arithmetic.

R1  The outer code: bits Tr(v P(u)) over (u, v) in F_Q^2 for P of degree < Q/4.  Least weight of a nonzero
    codeword >= 3J/8 (Q = 8 by enumeration of all codewords, Q = 16 by non-root counts); with weight
    > 0.2 J, any 0.8 J columns have full row rank (random column sets, Q = 8).
R2  Syndromes: every r columns of the r x N Vandermonde matrix over GF(N) are independent (N = 16, r = 3,
    all 560 sets); omitted cells are recovered from the syndrome and the other cells.
R3  Programming: two blanks with the same omitted positions and unomitted contents but different
    common syndromes on a set S of pairs; taking the first region from the second blank on any subset
    of S gives raw bits exactly that subset (all subsets).
R4  Safe omitted cells, scaled simulation: G = 6 regions of N = 200,000 cells, cells read at most 2 times
    count as low-read (so p = G^-2), cuts every m = floor(p^2 N / J^2) reads, random labels.  Usable
    low-read cells per region: mean against p * (low-read cells), variance against N (1 + 2 m).
R5  The entropy arithmetic at sample sizes: what a, C the stated inequalities need."""
import itertools, random, sys
from math import log2, comb, ceil, floor, e
sys.path.insert(0, ".")
from lemma_core import GF, reduce_basis
random.seed(1890)
par = lambda x: bin(x).count("1") & 1

print("R1")
for r in (3, 4):
    F = GF(r); Q = 1 << r; J = Q * Q; deg = Q // 4
    tr = []
    for x in range(Q):
        acc = 0; y = x
        for _ in range(r): acc ^= y; y = F.mul(y, y)
        tr.append(acc & 1)
    def ev(P, u):
        acc = 0
        for c in reversed(P): acc = F.mul(acc, u) ^ c
        return acc
    mn = J
    for P in itertools.product(range(Q), repeat=deg):
        if not any(P): continue
        nonroots = sum(1 for u in range(Q) if ev(P, u)); mn = min(mn, nonroots * (Q // 2))
        if r == 3: assert sum(tr[F.mul(v, ev(P, u))] for u in range(Q) for v in range(Q)) == nonroots * (Q // 2)
    assert 8 * mn >= 3 * J
    line = f"  Q = {Q}, J = {J}: least weight of a nonzero codeword {mn} >= 3J/8 = {3 * J // 8}"
    if r == 3:
        rows = []                                                 # the binary generator: one row per message bit
        for i in range(deg):
            for bit in range(r):
                P = [0] * deg; P[i] = 1 << bit
                rows.append(sum(tr[F.mul(v, ev(P, u))] << (u * Q + v) for u in range(Q) for v in range(Q)))
        ok = 0
        for trial in range(300):
            cols = random.sample(range(J), ceil(0.8 * J)); mask = sum(1 << c for c in cols)
            assert len(reduce_basis([rw & mask for rw in rows])) == len(rows); ok += 1
        line += f"; {ok} random sets of 0.8 J columns all have full row rank {len(rows)}"
    print(line)

print("R2, R3")
F = GF(4); N = 16; rr = 3
def syndrome(cells): return tuple(__import__("functools").reduce(lambda a, b: a ^ b, (F.mul(cells[i], F.pw(i, e2)) for i in range(N)), 0) for e2 in range(rr))
def det3(cols):
    m = [[F.pw(c, e2) for c in cols] for e2 in range(rr)]
    return (F.mul(m[0][0], F.mul(m[1][1], m[2][2]) ^ F.mul(m[1][2], m[2][1])) ^ F.mul(m[0][1], F.mul(m[1][0], m[2][2]) ^ F.mul(m[1][2], m[2][0]))
            ^ F.mul(m[0][2], F.mul(m[1][0], m[2][1]) ^ F.mul(m[1][1], m[2][0])))
assert all(det3(c) for c in itertools.combinations(range(N), rr))
def fill(known, omitted, target):
    """the unique values on the omitted cells giving the target syndrome"""
    sols = []
    for vals in itertools.product(range(N), repeat=rr):
        cells = known[:]
        for pos, v in zip(omitted, vals): cells[pos] = v
        if syndrome(cells) == target: sols.append(cells)
    assert len(sols) == 1; return sols[0]
cnt = 0
for trial in range(12):
    Jp = 4; om = [[random.sample(range(N), rr) for _ in range(2)] for _ in range(Jp)]
    known = [[[random.randrange(N) for _ in range(N)] for _ in range(2)] for _ in range(Jp)]
    sX = [tuple(random.randrange(N) for _ in range(rr)) for _ in range(Jp)]; S = random.sample(range(Jp), 3)
    sY = [tuple(random.randrange(N) for _ in range(rr)) if j in S else sX[j] for j in range(Jp)]
    if any(sX[j] == sY[j] for j in S): continue
    X = [[fill(known[j][sd], om[j][sd], sX[j]) for sd in range(2)] for j in range(Jp)]
    Y = [[fill(known[j][sd], om[j][sd], sY[j]) for sd in range(2)] for j in range(Jp)]
    for j in range(Jp):
        if j not in S: assert X[j] == Y[j]
    for sub in range(1 << len(S)):
        mixed = [[(Y[j][0] if (j in S and (sub >> S.index(j)) & 1) else X[j][0]), X[j][1]] for j in range(Jp)]
        raw = [int(syndrome(mixed[j][0]) != syndrome(mixed[j][1])) for j in range(Jp)]
        assert raw == [1 if (j in S and (sub >> S.index(j)) & 1) else 0 for j in range(Jp)]
    cnt += 1
print(f"  GF(16), r = 3: all 560 column triples independent; omitted cells uniquely recovered; {cnt} pairs of blanks, all subsets of the changed pairs: raw bits equal the chosen subset, unchanged pairs identical")

print("R4")
G = 6; Jh = 3; N = 200000; tau = 2; p = G ** -tau; m = max(1, floor(p * p * N / (Jh * Jh)))
reads = []
for _ in range(G * N):                                           # about one read per cell on average, skewed and with runs
    if reads and random.random() < 0.5: reg, cell = reads[-1]; reads.append((reg, (cell + random.choice((1, 1, 2, 7))) % N))
    else: reads.append((random.randrange(G), int(N * random.random() ** 1.5)))
seg_of = [i // m for i in range(len(reads))]; nseg = seg_of[-1] + 1
cellsegs = {}
for i, rc in enumerate(reads): cellsegs.setdefault(rc, []).append(seg_of[i])
low = {reg: [] for reg in range(G)}; nreads = {}
for rc, segs in cellsegs.items(): nreads[rc] = len(segs)
for reg in range(G):
    for cell in range(N):
        k2 = nreads.get((reg, cell), 0)
        if k2 <= tau: low[reg].append(tuple(sorted(set(cellsegs.get((reg, cell), [])))))
stats = {reg: [] for reg in range(G)}
for trial in range(30):
    lab = [random.randrange(G) for _ in range(nseg)]
    for reg in range(G): stats[reg].append(sum(1 for segs in low[reg] if all(lab[sg] == reg for sg in segs)))
for reg in range(G):
    xs = stats[reg]; mean = sum(xs) / len(xs); var = sum((x - mean) ** 2 for x in xs) / (len(xs) - 1)
    assert mean >= 0.98 * p * len(low[reg]) and var <= N * (1 + tau * m) and min(xs) >= p * len(low[reg]) / 2
print(f"  p = {p:.4f}, m = {m}, {nseg} segments: in every region, over 30 labelings, the usable low-read cells average at least p * (low-read cells) (e.g. {sum(stats[0]) / 30:.0f} against {p * len(low[0]):.0f}), "
      f"with variance {max(sum((x - sum(v) / 30) ** 2 for x in v) / 29 for v in stats.values()):.0f} <= N(1 + 2m) = {N * (1 + tau * m)}, and never below half the expectation")

print("R5")
for (lgn, B, d) in ((20, 2, 1), (20, 2, 3), (40, 3, 1)):
    lgM = B * lgn; lgQ = lgM + 4; lgJ = 2 * lgQ; lg_inv_p = 200 * d * (lgJ + 1)
    need_b = (2 * 0.95 * (lg_inv_p + log2(4 * e) + 1)) / 0.04       # subset indices 2k r log2(eN/r) < 0.04 J r b, with eN/r about 4e/p
    a_need = (need_b + lgJ) / lgn
    lgC = 3 * lgJ + 2 * lg_inv_p - (lgJ - lg_inv_p) + 10             # (d J^3 / p^2)(s + n^2) < 0.04 J (pN/4) b  =>  s + n^2 < L / (about J^3 p^-3 polylog)
    lgC = 3 * lgJ + 3 * lg_inv_p
    print(f"  n = 2^{lgn}, M = n^{B}, d = {d}: log2(1/p) = {lg_inv_p}; subset indices need b = log2 N > {need_b:.0f}, i.e. a + g(a) > about {a_need:.0f}; "
          f"segments about 2^{1 + 3 * lgJ + 2 * lg_inv_p}; the record bound needs C > about {lgC / lgn:.0f} (so that s + n^2 < L / n^C); savings 0.95 J r b against overhead < 0.08 J r b leave > 2^(0.87 J r b) blanks per record, above 2^J 2^(0.8 J r b)")
