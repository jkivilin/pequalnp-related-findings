#!/usr/bin/env python3
"""Project 191 (post 20346696): exact small checks and the constants.

B1  The code: the mean over columns (u, v) of (-1)^(c . column) is (number of roots of P_c)/q, at most
    (d - 1)/q.  All characters for q = 8 (d = 3) and q = 16 (d = 3).
B2  The tree test is a property of the outside values: for random decision trees, a random sample and
    fixed outside values, "both forced paths avoid the other sampled bits" has the same truth value on
    every assignment of the sampled bits, and then the label set depends on the own bit only.
B3  Constants: the covariance bound (2^j - 1)/256 <= 15 j/1024 for j <= 4; the variance budget; the
    binomial tail; the codimension bound k <= 6; the colour count.
B4  Simulation of the side assignment with lists of four labels, each label in at most m/60 lists per
    side: how often both sides have at least m/64 usable positions.
B5  The branching-program splice on a toy: two accepting paths with the same boundary nodes and label
    sets as in the conclusion give an accepting computation on the mixed input."""
import itertools, random, sys
from math import log2, exp, comb
sys.path.insert(0, ".")
from lemma_core import GF
random.seed(191)
par = lambda x: bin(x).count("1") & 1

print("B1")
for (b, d) in ((3, 3), (4, 3)):
    F = GF(b); q = 1 << b
    tr = []
    for x in range(q):
        acc = 0; y = x
        for _ in range(b): acc ^= y; y = F.mul(y, y)
        tr.append(acc & 1)
    worst = 0
    for P in itertools.product(range(q), repeat=d):
        if not any(P): continue
        s = 0; roots = 0
        for u in range(q):
            acc = 0
            for c in reversed(P): acc = F.mul(acc, u) ^ c
            roots += acc == 0
            for v in range(q): s += 1 - 2 * tr[F.mul(v, acc)]
        assert s == roots * q and roots <= d - 1; worst = max(worst, roots)
    print(f"  q = {q}, degree < {d}: every nontrivial character has mean (roots)/q, at most {worst}/{q} = (d-1)/q")
print("  with d = floor(q/256): mean <= (d-1)/q < 1/256")

print("B2")
def make_tree(depth, nbits, nlab):
    if depth == 0: return ("leaf", tuple(sorted(random.sample(range(nlab), random.randint(0, 2)))))
    return ("node", random.randrange(nbits), make_tree(depth - 1, nbits, nlab), make_tree(depth - 1, nbits, nlab))
def run_tree(tree, bits, forced_pos, forced_val, sampled):
    """returns (leaf labels or None, touched_other_sampled)"""
    touched = False
    while tree[0] == "node":
        p = tree[1]
        if p == forced_pos: v = forced_val
        else:
            v = bits[p]
            if p in sampled: touched = True
        tree = tree[2 + v]
    return tree[1], touched
cnt = 0; passing_total = 0
for trial in range(40):
    nbits = 24; sampled = set(random.sample(range(nbits), 6)); trees = {i: make_tree(3, nbits, 16) for i in sampled}
    outside = [random.randrange(2) for _ in range(nbits)]
    verdicts = {}
    for assign in itertools.product(range(2), repeat=len(sampled)):
        bits = outside[:]
        for p, v in zip(sorted(sampled), assign): bits[p] = v
        for i in sampled:
            res = [run_tree(trees[i], bits, i, fv, sampled) for fv in (0, 1)]
            ok = not res[0][1] and not res[1][1]
            verdicts.setdefault(i, set()).add((ok, (res[0][0], res[1][0]) if ok else None))
    for i in sampled:
        assert len(verdicts[i]) == 1                           # the same verdict and, when passing, the same two label sets on every member
        passing_total += next(iter(verdicts[i]))[0]
    cnt += 1
print(f"  {cnt} random instances (24 bits, 6 sampled, depth-3 trees), all 64 assignments of the sampled bits: the test verdict of every sampled position is the same on all members, and a passing position's two label sets are fixed ({passing_total} of {6 * cnt} positions pass)")

print("B3")
assert all((2 ** j - 1) / 256 <= 15 * j / 1024 for j in range(0, 5))
m = 10 ** 6
var_side = m * (1 / 16) * (15 / 16) + (15 / 1024) * (4 * m * m / 60)
print(f"  covariance bound holds for j = 0..4 (equality at j = 4); per-side variance <= m*15/256 + m^2/1024; two sides: {2 * var_side / m ** 2:.6f} m^2 < (3/64)^2 m^2 = {(3 / 64) ** 2:.6f} m^2 for large m (crossover m about {2 * (15 / 256) / ((3 / 64) ** 2 - 2 / 1024):.0f})")
print(f"  binomial tail: Bin(m/60, 1/2) <= m/126 has probability <= exp(-2 (m/120 - m/126)^2 / (m/60)) = exp(-m/{1 / (2 * (1 / 120 - 1 / 126) ** 2 * 60):.0f}); it must beat 2^(-r-h-1), so m must exceed about {log2(2.718281828) ** -1 * 1 / (2 * (1 / 120 - 1 / 126) ** 2 * 60):.0f} (r + h + 1)")
ks = [k for k in range(0, 12) if 1 / 64 <= 2 ** -k + 1 / 256]
print(f"  codimension: 1/64 <= 2^-k + 1/256 holds exactly for k <= {max(ks)}; so each span has codimension <= 6 and the intersection has dimension >= r - 12")
print("  colours: 2^(r - 12 - h - 1) members in one coset against 2^floor(r/4) colours; with h <= floor(3r/4) - 15 the exponent difference is at least 2")

print("B4")
m = 6000; nlab = 1024; cap = m // 60
def make_lists():
    counts = [0] * nlab; lists = []
    for _ in range(m):
        k = random.choice((2, 3, 4, 4)); lab = []
        while len(lab) < k:
            l = random.randrange(64) if random.random() < 0.5 else random.randrange(nlab)      # skewed towards 64 popular labels
            if counts[l] < cap and l not in lab: lab.append(l); counts[l] += 1
        lists.append((lab, 4 - k))                               # padded with 4 - k private dummies
    return lists
LX, LY = make_lists(), make_lists(); ok = 0; mins = []
for trial in range(300):
    side = [random.randrange(2) for _ in range(nlab)]
    ux = sum(1 for lab, dummies in LX if all(side[l] == 0 for l in lab) and random.getrandbits(dummies) == 0)
    uy = sum(1 for lab, dummies in LY if all(side[l] == 1 for l in lab) and random.getrandbits(dummies) == (1 << dummies) - 1)
    ok += ux >= m / 64 and uy >= m / 64; mins.append(min(ux, uy))
print(f"  m = {m}, lists skewed towards 64 popular labels, cap m/60 = {cap}: both sides have >= m/64 = {m / 64:.0f} usable positions in {ok} of 300 random assignments (mean of the smaller side {sum(mins) / 300:.0f}, expectation m/16 = {m / 16:.0f})")

print("B5")
cnt = 0
for trial in range(200):
    nseg = 6; nx = ny = 10
    # two blanks' paths as lists of segments; a segment is a list of (side, position) reads; label sets of a position = segments reading it
    def rand_path(): return [[(random.choice("xy"), random.randrange(nx)) for _ in range(random.randint(1, 5))] for _ in range(nseg)]
    p1, p2 = rand_path(), rand_path()
    x = [random.randrange(2) for _ in range(nx)]; y = [random.randrange(2) for _ in range(ny)]; X = x[:]; Y = y[:]
    lab = lambda path, side, pos: {s for s, seg in enumerate(path) if (side, pos) in seg}
    # choose differing positions whose labels (in both paths) are disjoint between the two sides
    segsA = set(random.sample(range(nseg), 2))
    dx = [i for i in range(nx) if (lab(p1, "x", i) | lab(p2, "x", i)) <= segsA and random.random() < 0.7]
    dy = [i for i in range(ny) if not ((lab(p1, "y", i) | lab(p2, "y", i)) & segsA) and random.random() < 0.7]
    for i in dx: X[i] ^= 1
    for i in dy: Y[i] ^= 1
    A = set().union(*[lab(p1, "x", i) | lab(p2, "x", i) for i in dx]) if dx else set()
    Bs = set().union(*[lab(p1, "y", i) | lab(p2, "y", i) for i in dy]) if dy else set()
    assert not (A & Bs)
    # the mixed computation on (x, Y): path 1 on segments in A, path 2 elsewhere; every read must see the value its own path saw
    for s in range(nseg):
        if s in A:
            for (side, pos) in p1[s]: assert (x if side == "x" else Y)[pos] == (x if side == "x" else y)[pos]
        else:
            for (side, pos) in p2[s]: assert (x if side == "x" else Y)[pos] == (X if side == "x" else Y)[pos]
    cnt += 1
print(f"  {cnt} random pairs of segmented paths with label-disjoint changes: on the mixed input (x, Y) every read of the spliced path sees the value its source path saw")
