#!/usr/bin/env python3
"""Exact small checks for project 114.

Part 1 (structure).  For the quadratic sampler, with advice a = (prefix, suffix):
  H_z(a) = M_prefix(z) + suffix, where z -> M_prefix(z) is GF(2)-linear.
So every sample set S_a = {(z, H_z(a))} is an affine subspace (the graph of an affine map of z),
and for a fixed prefix the 2^j suffixes give translates that partition all 2^(k+j) tapes.

Part 2 (evaluation-only selectors).  Menu of T = 2^t maps: the quadratic construction on n + t
advice bits with the first t bits fixed to the menu index.  A selector may evaluate the verifier
at up to q cells (row, z, y), adaptively, and then names a map.  The adversary answers every
query with 0, lets the selector finish (it names map tau), and then publishes the block attack
against map tau with the queried cells set to 0.  Checked exactly, for random selectors:
  - rerunning the selector on the published table gives the same tau (a fixed point);
  - every row has density <= 1/3;
  - every advice string sees strictly more than 1/2 on the row of its block."""
import random
from fractions import Fraction as Fr

IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}
def gmul(a, b, k):
    r = 0
    for i in range(k):
        if (b >> i) & 1: r ^= a << i
    for i in range(2 * k - 2, k - 1, -1):
        if (r >> i) & 1: r ^= IRR[k] << (i - k)
    return r
def par(x): return bin(x).count("1") & 1

def build(k, j, l):
    K = 1 << k; n = l + j
    ju = min(j, k); jv = j - ju
    HT = []
    for z in range(K):
        z2 = gmul(z, z, k); row = []
        for w in range(1 << j):
            u = (w >> jv) << (k - ju)
            v = (w & ((1 << jv) - 1)) << (k - jv) if jv else 0
            t = gmul(u, z, k) ^ gmul(v, z2, k)
            row.append(((t >> (k - l)) << j) | w)
        HT.append(row)
    return [[sum(par(a & HT[z][1 << i]) << i for i in range(j)) for a in range(1 << n)]
            for z in range(K)]

# ---- Part 1
cnt = 0
for (k, j, l) in [(2, 1, 1), (2, 2, 2), (3, 2, 2), (3, 3, 2), (3, 4, 2), (4, 2, 3), (4, 3, 3),
                  (4, 5, 1), (5, 2, 4), (5, 4, 2)]:
    K = 1 << k; J = 1 << j; n = l + j
    H = build(k, j, l)
    for pre in range(1 << l):
        M = [H[z][pre << j] for z in range(K)]                 # suffix 0
        assert all(M[z1 ^ z2] == M[z1] ^ M[z2] for z1 in range(K) for z2 in range(K))
        seen = set()
        for suf in range(J):
            a = (pre << j) | suf
            S = {(z, H[z][a]) for z in range(K)}
            assert all(H[z][a] == M[z] ^ suf for z in range(K))
            assert not (S & seen); seen |= S
        assert len(seen) == K * J
        cnt += 1
print(f"part 1: affine structure and partition by suffix translates hold for {cnt} prefixes")

# ---- Part 2
random.seed(11)
k, j, l, t = 5, 2, 2, 2
n = l + j; K = 1 << k; J = 1 << j; T = 1 << t; N = 1 << n
Hbig = build(k, j, l + t)                                      # advice (menu, prefix, suffix)
H = [[[Hbig[z][(m << n) | a] for a in range(N)] for z in range(K)] for m in range(T)]
B = 1 << (l + 1); cut = 5 * K // 8
def attack_rows(m):
    rows = []
    for beta in range(B):
        A = [a for a in range(N) if a >> (n - l - 1) == beta]
        rows.append({(z, H[m][z][a]) for z in range(cut) for a in A})
    return rows
ATT = [attack_rows(m) for m in range(T)]
for m in range(T):
    for beta in range(B):
        assert Fr(len(ATT[m][beta]), K * J) <= Fr(5, 16)

def run_selector(sel, value):
    """sel: dict mapping the tuple of answers so far to a query cell or ('out', map)."""
    ans = (); asked = []
    while True:
        node = sel(ans)
        if node[0] == "out": return node[1], asked
        asked.append(node[1]); ans = ans + (value(node[1]),)

def random_selector(q):
    memo = {}
    def sel(ans):
        if ans not in memo:
            if len(ans) == q: memo[ans] = ("out", random.randrange(T))
            else: memo[ans] = ("ask", (random.randrange(B), random.randrange(K), random.randrange(J)))
        return memo[ans]
    return sel

trials = 0; worst = Fr(1)
for q in (1, 2, 3):
    for _ in range(400):
        sel = random_selector(q)
        tau, asked = run_selector(sel, lambda c: 0)
        patched = set(asked)
        table = lambda c, tau=tau, patched=patched: 0 if c in patched else int((c[1], c[2]) in ATT[tau][c[0]])
        tau2, asked2 = run_selector(sel, table)
        assert tau2 == tau and asked2 == asked
        for beta in range(B):
            assert Fr(sum(table((beta, z, y)) for z in range(K) for y in range(J)), K * J) <= Fr(1, 3)
            for a in range(N):
                if a >> (n - l - 1) != beta: continue
                s = Fr(sum(table((beta, z, H[tau][z][a])) for z in range(K)), K)
                assert s > Fr(1, 2)
                worst = min(worst, s)
        trials += 1
print(f"part 2: k={k} j={j} l={l} n={n} T={T}, {B} blocks: {trials} random evaluation selectors "
      f"(q = 1, 2, 3 queries): fixed point found every time, densities <= 1/3, "
      f"every advice still sees > 1/2 (smallest {worst} = {float(worst):.4f})")
