#!/usr/bin/env python3
"""Project 182 (post 20345448): exact small checks.

A1  Outer code: columns indexed by (x, y) in GF(Q)^2, entry l(y x^i), 0 <= i < P.  Every nonzero
    combination of the P rows has weight >= 3 Q^2 / 8 when Q >= 4P (all combinations enumerated).
A2  Restricting a quadratic form to a subspace of codimension c lowers its polar rank by at most 2c.
A3  The programming lemma end to end at P = 2, Q = 8: 64 blocks, one inner-product gate per block on
    2 free bits (N = 128).  After 15 < N/8 parity probes (random, and adversarial single-bit probes
    that kill gates), every nonzero output combination keeps polar rank >= N/8 on the consistent
    subspace, and all 4 configurations are reached by assignments that replay every probe.
T1  The tree forest for bit probes, simulated: every legal single pointer-bit flip changes exactly
    the root of its tree and colour; sets of flips of one colour change exactly the roots of the
    trees and colour they touch; mixed colours can fail.
T2  Missed pointer positions per gate for growing forests (the O(G) claim)."""
import itertools, random, sys
from math import log2
sys.path.insert(0, ".")
from lemma_core import GF, reduce_basis, in_span, rank, nullspace_functionals
random.seed(182)
par = lambda x: bin(x).count("1") & 1

print("A1")
codes = {}
for (r, P) in ((3, 2), (4, 4), (5, 8)):
    F = GF(r); Q = 1 << r; ell = lambda z: z & 1
    rows = []
    for i in range(P):
        row = 0; pos = 0
        for x in range(Q):
            xi = 1
            for _ in range(i): xi = F.mul(xi, x)
            for y in range(Q):
                row |= ell(F.mul(y, xi)) << pos; pos += 1
        rows.append(row)
    mn = Q * Q
    for c in range(1, 1 << P):
        v = 0
        for i in range(P):
            if (c >> i) & 1: v ^= rows[i]
        mn = min(mn, bin(v).count("1"))
    assert 8 * mn >= 3 * Q * Q; codes[(r, P)] = rows
    print(f"  Q = {Q}, P = {P}: least weight over all {2 ** P - 1} nonzero combinations is {mn} of {Q * Q} blocks (3m/8 = {3 * Q * Q // 8}; exact value (Q-P+1)Q/2 = {(Q - P + 1) * Q // 2})")

print("A2")
cnt = 0; tight = 0
for trial in range(300):
    n = 12; up = [random.getrandbits(n) & ((1 << n) - (1 << (i + 1))) for i in range(n)]
    if trial % 3 == 0: up = [u & random.getrandbits(n) & random.getrandbits(n) for u in up]
    def B(u, v): return sum(par(up[i] & v) for i in range(n) if (u >> i) & 1) ^ sum(par(up[i] & u) for i in range(n) if (v >> i) & 1) & 1
    def prank(basis): return rank([sum((B(a, b) & 1) << j for j, b in enumerate(basis)) for a in basis])
    full = prank([1 << i for i in range(n)]); c = random.randint(1, 5)
    sub = nullspace_functionals([random.getrandbits(n) for _ in range(c)], n); codim = n - len(sub)
    rr = prank(sub); assert rr >= full - 2 * codim; tight += (rr == full - 2 * codim and codim > 0); cnt += 1
print(f"  {cnt} random forms on 12 bits and subspaces of codimension <= 5: restricted polar rank >= rank - 2 codim (equality in {tight} cases)")

print("A3")
P, Q = 2, 8; m = 64; N = 2 * m; rows = codes[(3, 2)]
def config(z):                                                  # z: N-bit assignment; gate b has bits (2b, 2b+1)
    beta = sum((((z >> (2 * b)) & (z >> (2 * b + 1))) & 1) << b for b in range(m))
    return tuple(par(rows[i] & beta) for i in range(P))
def polar_rank(c, basis):
    supp = 0
    for i in range(P):
        if (c >> i) & 1: supp ^= rows[i]
    def Bf(u, v):
        t = 0
        for b in range(m):
            if (supp >> b) & 1: t ^= (((u >> (2 * b)) & (v >> (2 * b + 1))) ^ ((u >> (2 * b + 1)) & (v >> (2 * b)))) & 1
        return t
    return rank([sum(Bf(a, bb) << j for j, bb in enumerate(basis)) for a in basis])
for mode in ("random", "single-bit", "single-bit on one combination", "mixed"):
    nprobe = 15
    if mode == "random": probes = [random.getrandbits(N) for _ in range(nprobe)]
    elif mode == "single-bit": probes = [1 << (2 * b) for b in random.sample(range(m), nprobe)]
    elif mode == "single-bit on one combination":
        supp = rows[0] ^ rows[1]; blocks = [b for b in range(m) if (supp >> b) & 1]; probes = [1 << (2 * b) for b in random.sample(blocks, nprobe)]
    else: probes = [1 << (2 * b) for b in random.sample(range(m), 8)] + [random.getrandbits(N) for _ in range(7)]
    sub = nullspace_functionals(probes, N); assert N - len(sub) <= nprobe      # template answers are all 0, so the consistent set is this subspace
    ranks = [polar_rank(c, sub) for c in range(1, 1 << P)]; assert min(ranks) >= N // 8
    seen = {}
    for _ in range(400):
        z = 0
        for b in sub:
            if random.getrandbits(1): z ^= b
        assert all(par(p & z) == 0 for p in probes); seen[config(z)] = seen.get(config(z), 0) + 1
    assert len(seen) == 4
    print(f"  probes {mode}: codimension {N - len(sub)} < N/8 = {N // 8}; restricted polar ranks of the 3 nonzero combinations {ranks} (>= {N // 8}); all 4 configurations reached with every probe answer unchanged (counts {sorted(seen.values())} of 400)")

print("T1")
def build(M0, depth, e):
    """addresses: constants at 2^e (value 1) and 2^e + 1 (value 0); then level 0 with 2*M0 gates, level 1 with M0, ...; returns gates list"""
    start = (1 << e) + 2; gates = {}; levels = []; addr = start
    for j in range(depth + 1):
        cntg = (2 * M0) >> j; levels.append((addr, cntg)); addr += cntg
    const = {1: 1 << e, 0: (1 << e) + 1}
    for j, (a0, cntg) in enumerate(levels):
        for i in range(cntg):
            a = a0 + i; col = par(a)
            if j == 0: ptrs = [const[col], const[col]]
            else:
                pa0 = levels[j - 1][0]; pair = i // 2                # parent pair `pair` combines child pairs 2*pair and 2*pair+1
                ch = [pa0 + 2 * (2 * pair) + k for k in range(2)] + [pa0 + 2 * (2 * pair + 1) + k for k in range(2)]
                ptrs = [c for c in ch if par(c) == col]; assert len(ptrs) == 2
            gates[a] = (col, ptrs)
    return gates, levels, start, addr
def evalf(gates, e, mods):
    val = {1 << e: 1, (1 << e) + 1: 0}
    for a in sorted(gates):
        col, ptrs = gates[a]; p = [ptrs[o] ^ mods.get((a, o), 0) for o in range(2)]
        val[a] = (val[p[0]] & val[p[1]]) if col else (val[p[0]] | val[p[1]])
    return val
M0, depth, e = 8, 2, 3
gates, levels, start, end = build(M0, depth, e); w = end.bit_length()
blank = evalf(gates, e, {}); assert all(blank[a] == par(a) for a in gates)
def legal(a, o, j):
    new = gates[a][1][o] ^ (1 << j); return (1 << e) <= new < a
sw = [(a, o, j) for a in gates for o in range(2) for j in range(w) if legal(a, o, j)]
root0, nroots = levels[-1]
def tree_root(a):                                                # the root of gate a's tree with a's colour
    for j, (a0, cntg) in enumerate(levels):
        if a0 <= a < a0 + cntg:
            pair = (a - a0) // 2; pair >>= (depth - j)
            return next(r for r in (root0 + 2 * pair, root0 + 2 * pair + 1) if par(r) == par(a))
for (a, o, j) in sw:
    val = evalf(gates, e, {(a, o): 1 << j}); changed = [r for r in range(root0, root0 + nroots) if val[r] != blank[r]]
    assert changed == [tree_root(a)]
multi = 0
for trial in range(3000):
    col = random.randrange(2); pool = [s for s in sw if par(s[0]) == col]; chosen = random.sample(pool, random.randint(1, 6)); mods = {}
    for (a, o, j) in chosen: mods[(a, o)] = mods.get((a, o), 0) ^ (1 << j) if (a, o) not in mods else mods[(a, o)]
    used = [(a, o) for (a, o) in mods]
    val = evalf(gates, e, mods); changed = {r for r in range(root0, root0 + nroots) if val[r] != blank[r]}
    assert changed == {tree_root(a) for (a, o) in used}; multi += 1
fails = 0; tot = 0
for trial in range(4000):
    s1, s2 = random.sample(sw, 2)
    if par(s1[0]) == par(s2[0]) or (s1[0], s1[1]) == (s2[0], s2[1]): continue
    val = evalf(gates, e, {(s1[0], s1[1]): 1 << s1[2], (s2[0], s2[1]): 1 << s2[2]}); changed = {r for r in range(root0, root0 + nroots) if val[r] != blank[r]}
    tot += 1; fails += (changed != {tree_root(s1[0]), tree_root(s2[0])})
print(f"  forest with {len(gates)} gates (16 leaves-level gates, depth 2), {len(sw)} legal switches: every single flip changes exactly the root of its tree and colour; {multi} random same-colour sets change exactly the touched roots; "
      f"mixed colours fail in {fails} of {tot} pairs")

print("T2")
for lg in (10, 13, 16, 19):
    for depth_rule in ("2 log log G", "full"):
        M0 = 1 << (lg - 2); depth = max(1, round(2 * log2(lg))) if depth_rule == "2 log log G" else lg - 3
        depth = min(depth, lg - 3); e = 4
        start = (1 << e) + 2; addr = start; missed = 0; fields = 0; G = 0; wbits = None
        lv = []
        for j in range(depth + 1):
            cntg = (2 * M0) >> j; lv.append((addr, cntg)); addr += cntg
        wbits = addr.bit_length()
        for j, (a0, cntg) in enumerate(lv):
            for i in range(cntg):
                a = a0 + i
                if j == 0: targets = [(1 << e) + (0 if par(a) else 1)] * 2
                else:
                    pa0 = lv[j - 1][0]; pair = i // 2; ch = [pa0 + 4 * pair + k for k in range(4)]; targets = [c for c in ch if par(c) == par(a)]
                for t in targets:
                    usable = sum(1 for b in range(wbits) if (1 << e) <= (t ^ (1 << b)) < a)
                    missed += wbits - usable; fields += 1
                G += 1
        print(f"  G = {G} (2^{lg - 1} leaf-level gates, depth {depth}, rule {depth_rule}): pointer width {wbits}; missed positions {missed} = {missed / G:.2f} per gate; switches are {1 - missed / (fields * wbits):.4f} of the pointer bits; roots {lv[-1][1]}")
