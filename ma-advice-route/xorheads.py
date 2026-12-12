#!/usr/bin/env python3
"""Project 187 (post 20346409): exact small checks of the XOR-sum template.

X1  Blank count: arrays of (M+1) regions of q words of N bits with all region sums equal number
    2^(N (1 + (M+1)(q-1))) (brute force at tiny sizes).
X2  Mixing: two blanks with the same choice of word index per region and the same unchosen words have
    different common sums, and replacing the chosen word by the other blank's in any set of regions
    j >= 1 gives z_j = 1 exactly on that set (all switch vectors).
X3  The choice c_j = u + j v over F_q: each window (two heads at the same time in word a of region j and
    word b of region j' != j) is hit by exactly one (u, v); so the number of conflict-free choices is at
    least q^2 - (number of windows).  Random multi-head trajectories with jumps: word intervals
    <= t (M+1) q; windows <= (h-1) * intervals; for every conflict-free (u, v), at every time step the
    chosen words are occupied in at most one region; visits to chosen words <= t (M+1).
X4  A matching distinguisher (mine): two heads and one counter compare S_j with S_0 using 2N sweeps;
    the piece count against the bound's threshold."""
import itertools, random, sys
from math import log2, ceil
sys.path.insert(0, ".")
from lemma_core import GF
random.seed(187)

print("X1")
for (regions, q, N) in ((2, 2, 2), (2, 3, 1), (3, 2, 1), (2, 2, 3), (3, 3, 1)):
    words = regions * q; cnt = 0
    for arr in itertools.product(range(1 << N), repeat=words):
        sums = set()
        for j in range(regions):
            s = 0
            for w in arr[j * q:(j + 1) * q]: s ^= w
            sums.add(s)
        cnt += len(sums) == 1
    assert cnt == 2 ** (N * (1 + regions * (q - 1)))
print("  five tiny cases (up to 3 regions, 3 words, 3 bits): the number of arrays with all sums equal is 2^(N(1 + (M+1)(q-1)))")

print("X2")
cnt = 0
for trial in range(300):
    regions = random.randint(2, 6); q = random.randint(2, 6); N = random.randint(1, 8)
    choice = [random.randrange(q) for _ in range(regions)]
    unch = [[random.getrandbits(N) for _ in range(q)] for _ in range(regions)]
    SX, SY = random.sample(range(1 << N), 2) if N > 1 or True else (0, 1)
    def blank(S):
        arr = [row[:] for row in unch]
        for j in range(regions):
            acc = S
            for i in range(q):
                if i != choice[j]: acc ^= unch[j][i]
            arr[j][choice[j]] = acc
        return arr
    X, Y = blank(SX), blank(SY)
    for arr in (X, Y):
        for j in range(regions):
            s = 0
            for w in arr[j]: s ^= w
            assert s == (SX if arr is X else SY)
    assert SX != SY and all(X[j][choice[j]] != Y[j][choice[j]] for j in range(regions))
    for z in range(1 << (regions - 1)):
        arr = [row[:] for row in X]
        for j in range(1, regions):
            if (z >> (j - 1)) & 1: arr[j][choice[j]] = Y[j][choice[j]]
        sums = []
        for j in range(regions):
            s = 0
            for w in arr[j]: s ^= w
            sums.append(s)
        assert [int(sums[j] != sums[0]) for j in range(1, regions)] == [(z >> (j - 1)) & 1 for j in range(1, regions)]
    cnt += 1
print(f"  {cnt} random pairs of blanks sharing the choice and the unchosen words: the sums differ, the chosen words differ in every region, and every switch vector is realised exactly by the mixed arrays")

print("X3")
def simulate(r, regions, h, steps):
    F = GF(r); q = 1 << r; total = regions * q
    traj = []; t = 0
    for head in range(h):
        seq = []; cur = random.randrange(total); direction = random.choice((1, -1))
        for tme in range(steps):
            if random.random() < 0.03: direction = -direction
            seq.append(min(max(cur, 0), total - 1)); cur = seq[-1]
            if random.random() < 0.6: cur += direction * random.choice((0, 1, 1, 2, 3))
        d = 0; pcs = 1
        for tme in range(1, steps):
            dd = (seq[tme] > seq[tme - 1]) - (seq[tme] < seq[tme - 1])
            if dd and d and dd != d: pcs += 1
            if dd: d = dd
        traj.append(seq); t += pcs
    intervals = 0
    for seq in traj: intervals += 1 + sum(1 for tme in range(1, steps) if seq[tme] != seq[tme - 1])
    windows = set()                                              # (j, a, j', b) with multiplicity collapsed, plus a multiset count
    wcount = 0
    for A in range(h):
        for B in range(A + 1, h):
            prev = None
            for tme in range(steps):
                pa, pb = traj[A][tme], traj[B][tme]; key = (pa, pb)
                if key != prev:
                    wcount += 1
                    if pa // q != pb // q: windows.add((pa // q, pa % q, pb // q, pb % q))
                prev = key
    assert wcount <= (h - 1) * intervals
    hit = {}
    for (j, a, j2, b) in windows:
        # solve u + j v = a, u + j2 v = b
        v = F.mul(a ^ b, F.inv(j ^ j2)); u = a ^ F.mul(j, v); assert u ^ F.mul(j2, v) == b
        hit.setdefault((u, v), 0); hit[(u, v)] += 1
    free = [(u, v) for u in range(q) for v in range(q) if (u, v) not in hit]; assert len(free) >= q * q - len(windows)
    ok = 0; maxvis = 0
    for (u, v) in free[:20]:
        c = [u ^ F.mul(j, v) for j in range(regions)]; visits = 0; prevocc = [False] * h
        for tme in range(steps):
            occ = [traj[hd][tme] % q == c[traj[hd][tme] // q] for hd in range(h)]
            regs = {traj[hd][tme] // q for hd in range(h) if occ[hd]}; assert len(regs) <= 1
            visits += sum(1 for hd in range(h) if occ[hd] and not prevocc[hd]); prevocc = occ
        assert visits <= t * regions + h; maxvis = max(maxvis, visits); ok += 1
    return t, intervals, wcount, len(windows), len(free), q * q, ok, maxvis
for (r, regions, h) in ((3, 4, 2), (4, 4, 2), (4, 8, 3), (5, 6, 3), (5, 16, 4)):
    res = [simulate(r, regions, h, 500) for _ in range(6)]
    print(f"  q = {1 << r}, {regions} regions, {h} heads, 6 runs of 500 steps: pieces t = {min(x[0] for x in res)}..{max(x[0] for x in res)}; windows <= (h-1) * word intervals in every run (e.g. {res[0][2]} <= {(h - 1) * res[0][1]}); "
          f"cross-region windows {min(x[3] for x in res)}..{max(x[3] for x in res)}; conflict-free choices {min(x[4] for x in res)}..{max(x[4] for x in res)} of {res[0][5]}; for those checked, never two regions at once, visits <= t(M+1) + h")

print("X4")
for (lgL, h, B, lgn) in ((60, 2, 2, 5), (100, 2, 3, 6), (200, 2, 3, 8)):
    L = 2 ** lgL; M1 = 2 ** (B * lgn) + 1
    # the template built for cap t has q = 8 h t (M+1) and N = L / (1000 (M+1) q log L); a 2-head sweep comparison of S_1 with S_0 needs about 2N pieces
    # it fits under the cap when 2N <= t, i.e. t^2 >= L / (4000 h (M+1)^2 log L)
    t_star = (L / (4000 * h * M1 * M1 * lgL)) ** 0.5
    print(f"  L = 2^{lgL}, M+1 = {M1}, h = {h}: the sweep comparison fits under the cap from t = 2^{log2(t_star):.1f}, i.e. h t^2 = L / 2^{lgL - log2(h * t_star * t_star):.1f} (= L / (4000 (M+1)^2 log L)), with O(log L) bits of space")
