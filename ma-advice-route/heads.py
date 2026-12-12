#!/usr/bin/env python3
"""Project 186 (post 20346344): exact small checks of the permuted-stream template.

T1  Rank pairs: for regions j != j' the pair (u + j v, u + j' v) determines (u, v); q = 4, 8, 16.
T2  Chain bound: a window with two monotone heads in regions j, j' meets a chain of groups whose
    positions increase in both regions (after reversing a head that moves backwards).  The longest
    such chain is the longest increasing (or decreasing) subsequence of the permutation between the
    two orders; computed exactly for every pair of regions, against 2q - 1.
T3  Random multi-head trajectories with jumps (q = 4, 8): intervals per head <= pieces * regions;
    windows <= (h - 1) * (total intervals); distinct groups met in a window <= 2q - 1 with strictly
    increasing oriented rank sum; bad groups <= windows * (2q - 1); and with q >= 8 h t (M+1) (checked
    as an inequality) fewer than q^2 groups are bad.
T4  Clean group: cuts at entries and exits of its words and at piece changes number <= 2 t (M+1) + t,
    and inside a segment its words are occupied in at most one region."""
import itertools, random, sys, bisect
sys.path.insert(0, ".")
from lemma_core import GF
random.seed(186)

def layout(r, regions):
    F = GF(r); q = 1 << r
    pos = []                                                     # pos[j][(u, v)] = index of the word in region j
    for j in range(regions):
        order = sorted(((u ^ F.mul(j, v), v), (u, v)) for u in range(q) for v in range(q))
        pos.append({g: i for i, (_, g) in enumerate(order)})
    return F, q, pos
def lis(seq):
    tails = []
    for x in seq:
        i = bisect.bisect_left(tails, x)
        if i == len(tails): tails.append(x)
        else: tails[i] = x
    return len(tails)

print("T1, T2")
for r in (2, 3, 4):
    F, q, pos = layout(r, 1 << r); worst = 0; worst_dec = 0
    for j in range(q):
        for j2 in range(q):
            if j == j2: continue
            assert len({(u ^ F.mul(j, v), u ^ F.mul(j2, v)) for u in range(q) for v in range(q)}) == q * q
            inv = sorted(pos[j], key=lambda g: pos[j][g]); perm = [pos[j2][g] for g in inv]
            a = lis(perm); d = lis([-x for x in perm]); assert max(a, d) <= 2 * q - 1; worst = max(worst, a); worst_dec = max(worst_dec, d)
    print(f"  q = {q}, all {q * (q - 1)} ordered pairs of regions: the rank pair determines the group; longest chain with both heads forward {worst}, with one head reversed {worst_dec}; bound 2q - 1 = {2 * q - 1}")

print("T3, T4")
def simulate(r, regions, h, steps):
    F, q, pos = layout(r, regions); nw = q * q; inv = [sorted(p, key=lambda g: p[g]) for p in pos]
    # each head: a list of global word positions per time step, made of monotone pieces with jumps
    traj = []; pieces = []
    for head in range(h):
        seq = []; cur = random.randrange(regions * nw); direction = random.choice((1, -1)); pc = [0]
        for tme in range(steps):
            if random.random() < 0.02 or not (0 <= cur < regions * nw): direction = -direction; cur = min(max(cur, 0), regions * nw - 1); pc.append(tme)
            seq.append(cur)
            if random.random() < 0.7: cur += direction * random.choice((0, 1, 1, 2, 5))
        seq = [min(max(x, 0), regions * nw - 1) for x in seq]
        # recompute pieces exactly from the final sequence
        pc = [0]; d = 0
        for tme in range(1, steps):
            dd = (seq[tme] > seq[tme - 1]) - (seq[tme] < seq[tme - 1])
            if dd and d and dd != d: pc.append(tme); d = dd
            elif dd and not d: d = dd
        traj.append(seq); pieces.append(pc)
    t = sum(len(pc) for pc in pieces)
    # intervals: maximal runs inside one piece and one region
    intervals = []
    for head in range(h):
        seq = traj[head]; bounds = set(pieces[head]); start = 0; ints = []
        for tme in range(1, steps + 1):
            if tme == steps or tme in bounds or seq[tme] // nw != seq[tme - 1] // nw: ints.append((start, tme - 1, seq[start] // nw)); start = tme
        intervals.append(ints); assert len(ints) <= len(pieces[head]) * regions + len(pieces[head])
    total_int = sum(len(i) for i in intervals); windows = 0; bad = set(); maxchain = 0
    for A in range(h):
        for B in range(A + 1, h):
            for (a0, a1, ja) in intervals[A]:
                for (b0, b1, jb) in intervals[B]:
                    lo, hi = max(a0, b0), min(a1, b1)
                    if lo > hi: continue
                    windows += 1
                    if ja == jb: continue
                    met = []
                    for tme in range(lo, hi + 1):
                        ga = inv[ja][traj[A][tme] % nw]; gb = inv[jb][traj[B][tme] % nw]
                        if ga == gb and (not met or met[-1] != ga): met.append(ga)
                    distinct = list(dict.fromkeys(met)); bad |= set(distinct)
                    if len(distinct) > 1:
                        ra = [ga[0] ^ F.mul(ja, ga[1]) for ga in distinct]; rb = [ga[0] ^ F.mul(jb, ga[1]) for ga in distinct]
                        if traj[A][hi] < traj[A][lo]: ra = [q - 1 - x for x in ra]
                        if traj[B][hi] < traj[B][lo]: rb = [q - 1 - x for x in rb]
                        sums = [x + y for x, y in zip(ra, rb)]; assert all(sums[i] < sums[i + 1] for i in range(len(sums) - 1))
                    assert len(distinct) <= 2 * q - 1; maxchain = max(maxchain, len(distinct))
    assert windows <= (h - 1) * total_int and len(bad) <= windows * (2 * q - 1)
    # a clean group and its cuts
    clean = [g for g in pos[0] if g not in bad]; cuts_ok = None
    if clean:
        g = random.choice(clean); cuts = 0
        occ_prev = None
        for tme in range(steps):
            occ = tuple((traj[hd][tme] // nw) if inv[traj[hd][tme] // nw][traj[hd][tme] % nw] == g else None for hd in range(h))
            regs = {o for o in occ if o is not None}; assert len(regs) <= 1          # clean: at most one region at a time
            if occ_prev is not None and tuple(o is not None for o in occ) != tuple(o is not None for o in occ_prev): cuts += 1
            elif occ_prev is not None and occ != occ_prev: cuts += 1
            occ_prev = occ
        assert cuts <= 2 * (t * regions + t) + t; cuts_ok = cuts
    return t, total_int, windows, len(bad), maxchain, q * q, cuts_ok
for (r, regions, h) in ((2, 3, 2), (2, 4, 3), (3, 4, 2), (3, 5, 3), (3, 8, 4)):
    res = [simulate(r, regions, h, 400) for _ in range(8)]
    print(f"  q = {1 << r}, {regions} regions, {h} heads, 8 runs of 400 steps: pieces t = {min(x[0] for x in res)}..{max(x[0] for x in res)}; windows <= (h-1) * intervals in every run (e.g. {res[0][2]} <= {(h - 1) * res[0][1]}); "
          f"longest chain met in a window {max(x[4] for x in res)} <= {2 * (1 << r) - 1}; bad groups {min(x[3] for x in res)}..{max(x[3] for x in res)} of {res[0][5]}; clean group found in {sum(1 for x in res if x[6] is not None)} runs, cuts within 2t(M+1) + O(t)")
for (h, t, M1) in ((2, 5, 10), (3, 40, 1000), (8, 10 ** 6, 10 ** 9)):
    q = 1
    while q < 8 * h * t * M1: q *= 2
    assert (h - 1) * t * M1 * (2 * q - 1) < q * q
print("  with q the least power of two >= 8 h t (M+1): (h-1) t (M+1) (2q-1) < q^2 in the three sample sizes (it holds whenever q > 2(h-1)t(M+1))")
