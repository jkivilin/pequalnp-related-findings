#!/usr/bin/env python3
"""Project 181 (post 20345388): simulations of the two-colour chain rewrite and the programming step.

W1  Exhaustive, M = 8 chains, 2 layers after initialisation: every single switch flip makes exactly
    its chain end at the opposite value; every choice of at most one flip per chain within one
    colour flips exactly the chosen chains; flips in chains of both colours can fail (counted).
W2  The counting step as an inequality, against the worst reader: with more than a 4/P fraction of
    switches unread, some colour has unread switches in more than 2q^3/P triggers, and then at
    least P groups have >= q free triggers (q a power of two in [P^2, 2P^2]).
W3  End to end at P = 5, q = 32 (32,768 triggers, 65,536 chains, 4.2 million switches): for random
    and for concentrated readers leaving just over 4/P unread, a random P-bit configuration is
    programmed by flipping unread switches only; the modified gate list is evaluated, the trigger
    weights reduced mod q, and the Vandermonde sums decoded.
W4  The switch count: fraction of description bits that are switches, for several sizes."""
import itertools, random, sys
from math import log2, ceil
sys.path.insert(0, ".")
from lemma_core import GF
random.seed(181)
par = lambda x: bin(x).count("1") & 1

def evaluate(M, layers, mods):
    """chains of colour par(c); gate (l, c) = OR (colour 0) or AND (colour 1) of two pointers into layer l-1.
    mods: dict (l, c, operand) -> low-bit mask to XOR into that pointer"""
    val = [par(c) for c in range(M)]
    for l in range(1, layers + 1):
        new = [0] * M
        for c in range(M):
            a = val[c ^ mods.get((l, c, 0), 0)]; b = val[c ^ mods.get((l, c, 1), 0)]
            new[c] = (a & b) if par(c) else (a | b)
        val = new
    return val

print("W1")
M, layers, lb = 8, 2, 3
base = evaluate(M, layers, {}); assert base == [par(c) for c in range(M)]
switches = [(l, c, o, b) for l in range(1, layers + 1) for c in range(M) for o in range(2) for b in range(lb)]
for (l, c, o, b) in switches:
    out = evaluate(M, layers, {(l, c, o): 1 << b}); assert out == [v ^ (1 if x == c else 0) for x, v in enumerate(base)]
tot = 0
for colour in (0, 1):
    chains = [c for c in range(M) if par(c) == colour]; per = [None] + [(l, o, b) for l in range(1, layers + 1) for o in range(2) for b in range(lb)]
    for choice in itertools.product(per, repeat=len(chains)):
        mods = {}; chosen = set()
        for c, ch in zip(chains, choice):
            if ch: mods[(ch[0], c, ch[1])] = 1 << ch[2]; chosen.add(c)
        out = evaluate(M, layers, mods); assert out == [v ^ (1 if x in chosen else 0) for x, v in enumerate(base)]; tot += 1
fails = 0; mixed = 0
for s1 in switches:
    for s2 in switches:
        if par(s1[1]) != par(s2[1]):
            out = evaluate(M, layers, {(s1[0], s1[1], s1[2]): 1 << s1[3], (s2[0], s2[1], s2[2]): 1 << s2[3]})
            want = [v ^ (1 if x in (s1[1], s2[1]) else 0) for x, v in enumerate(base)]; mixed += 1; fails += (out != want)
print(f"  all {len(switches)} single flips: exactly that chain ends at the opposite value; all {tot} choices of at most one flip per chain within one colour: exactly the chosen chains flip")
print(f"  two flips in chains of different colours: {fails} of {mixed} pairs do not give the two intended flips, so the same-colour rule is needed")

print("W2")
checked = 0
for P in range(5, 200):
    q = 1
    while q < P * P: q *= 2
    assert P * P <= q <= 2 * P * P
    free = (2 * q ** 3) // P + 1                                 # more than 2q^3/P free triggers
    # worst case for the count of groups with >= q free triggers: fill groups completely, then q-1 in each remaining group
    best = None
    for full in range(0, q + 1):
        cap = full * q * q + (q - full) * (q - 1)
        if cap >= free: best = full; break
    assert best is not None and best >= P; checked += 1
print(f"  P = 5..199: with more than 2q^3/P free triggers, at least P groups have >= q free triggers even in the worst arrangement ({checked} values)")
print("  colour step: unread > (4/P) T; one colour has > (2/P) T unread; a trigger holds T/q^3 switches in all, so that colour has unread switches in > 2q^3/P triggers")

print("W3")
P, q, r = 5, 32, 5; F = GF(r); ntrig = q ** 3; M = 2 * ntrig; lbits = 16; layers = 2; per_chain = layers * 2 * lbits
alphas = list(range(1, q)) + [0]; alphas = alphas[:q]            # q distinct field elements
ell = lambda z: z & 1
def solve(rows, rhs):                                            # square system over GF(32)
    n = len(rows); A = [row[:] + [b] for row, b in zip(rows, rhs)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c]); A[c], A[p] = A[p], A[c]; iv = F.inv(A[c][c]); A[c] = [F.mul(iv, x) for x in A[c]]
        for i in range(n):
            if i != c and A[i][c]:
                f = A[i][c]; A[i] = [x ^ F.mul(f, y) for x, y in zip(A[i], A[c])]
    return [A[i][n] for i in range(n)]
def fpow(a, e):
    out = 1
    for _ in range(e): out = F.mul(out, a)
    return out
def run(reader):
    # unread[c] = 64-bit mask of unread switches of chain c
    if reader == "random":
        unread = [random.getrandbits(per_chain) | random.getrandbits(per_chain) | random.getrandbits(per_chain) for _ in range(M)]     # about 7/8 unread
    else:                                                        # concentrated: whole triggers read, leaving just over 4/P unread
        keep = int(ntrig * 4 / P) + 1 + (0 if reader == "concentrated" else 37); order = list(range(ntrig)); random.shuffle(order); un = set(order[:keep])
        unread = [((1 << per_chain) - 1) if (c >> 1) in un else 0 for c in range(M)]
    T = M * per_chain; nun = sum(bin(u).count("1") for u in unread); assert nun * P > 4 * T
    col = max((0, 1), key=lambda k: sum(bin(unread[c]).count("1") for c in range(M) if par(c) == k))
    freetr = [t for t in range(ntrig) if any(unread[c] and par(c) == col for c in (2 * t, 2 * t + 1))]
    assert len(freetr) * P > 2 * ntrig
    groups = {}
    for t in freetr: groups.setdefault(t // (q * q), []).append(t)
    good = [g for g, ts in groups.items() if len(ts) >= q]; assert len(good) >= P
    use = random.sample(good, P); target = [random.randrange(2) for _ in range(P)]
    want = [random.randrange(q) & ~1 | target[d] for d in range(P)]                    # field values with the right l-bit
    sym = solve([[fpow(alphas[g], d) for g in use] for d in range(P)], want)
    mods = {}; nflip = 0
    for g, s in zip(use, sym):                                   # fire s triggers of group g (weight s < q)
        for t in groups[g][:s]:
            c = next(c for c in (2 * t, 2 * t + 1) if par(c) == col and unread[c])
            bit = (unread[c] & -unread[c]).bit_length() - 1; lo = bit // lbits; l = 1 + lo // 2; o = lo % 2; b = bit % lbits
            mods[(l, c, o)] = 1 << b; nflip += 1
    val = evaluate(M, layers, mods)
    trig = [(val[2 * t] != par(2 * t)) | (val[2 * t + 1] != par(2 * t + 1)) for t in range(ntrig)]
    symbols = [sum(trig[g * q * q:(g + 1) * q * q]) % q for g in range(q)]
    conf = []
    for d in range(P):
        acc = 0
        for g in range(q):
            if symbols[g]: acc ^= F.mul(fpow(alphas[g], d), symbols[g])
        conf.append(ell(acc))
    assert conf == target
    return nun / T, len(freetr), len(good), nflip
for reader in ("random", "concentrated", "concentrated+"):
    for rep in range(2):
        fr, ft, gd, nf = run(reader)
        print(f"  reader {reader}: unread fraction {fr:.4f} (> 4/P = {4 / P}); {ft} free triggers (> 2q^3/P = {2 * ntrig // P}); {gd} groups with >= q free; {nf} unread switches flipped; decoded configuration = target")
assert all(v == par(c) for c, v in enumerate(evaluate(M, layers, {})))
print("  the template itself decodes to the zero configuration (no trigger fires)")

print("W4")
for lg in (30, 60, 200, 1000, 10000):
    G = 2 ** lg; w = lg + 1; lm = lg - ceil(log2(lg))             # M about G / log G chains
    type_bits = 2; frac = 2 * lm / (2 * w + type_bits)
    print(f"  G = 2^{lg}: switches are {frac:.4f} of the description bits; loss {1 - frac:.4f}; log2 log2 L / log2 L = {log2(lg + log2(2 * w + 2)) / (lg + log2(2 * w + 2)):.4f}")
