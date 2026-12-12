#!/usr/bin/env python3
"""Project 217 (post 20350515): exact small checks of the counting, the three probability trees and the grid step.

C1  Random circuits (binary gates with arbitrary truth tables), trimmed to the output cone: r used coins, g gates,
    h vertices feeding >= 2 ports, k nonaffine gates; h <= g + 1 - r.
C2  The h-tree (reveal multiply-used vertices in topological order, read-once evaluation in between) and the k-tree
    (affine slices, branch on the first argument of a nonaffine gate) give the exact acceptance probability
    (fractions), equal to brute force over all coin strings; depths <= h and <= k; every k-leaf is 0, 1/2 or 1.
C3  The grid: for random probability trees with L leaves, |grid mean over 2^G midpoints - exact mean| <= L / 2^G;
    midpoint decoding top-down with exact dyadic endpoints agrees with a direct interval lookup;
    and the fraction of blocks of 2^b consecutive midpoints with mean >= 1/2 is <= 2 * (grid mean).
C4  The parameter arithmetic."""
import itertools, random
from fractions import Fraction as Fr
from math import log2, ceil
random.seed(217)

def rand_circuit(r0, g0):
    nodes = [("coin", i) for i in range(r0)]
    for _ in range(g0):
        a = random.randrange(len(nodes)); b = random.randrange(len(nodes)); nodes.append(("gate", a, b, random.randrange(16)))
    # trim to the cone of the last node
    out = len(nodes) - 1; used = set(); stack = [out]
    while stack:
        v = stack.pop()
        if v in used: continue
        used.add(v)
        if nodes[v][0] == "gate": stack += [nodes[v][1], nodes[v][2]]
    order = sorted(used); idx = {v: i for i, v in enumerate(order)}
    return [(n[0], idx[n[1]], idx[n[2]], n[3]) if n[0] == "gate" else ("coin", None) for n in (nodes[v] for v in order)]
def tt(code, x, y): return (code >> (2 * x + y)) & 1
def anf(code):
    c0 = tt(code, 0, 0); c1 = c0 ^ tt(code, 1, 0); c2 = c0 ^ tt(code, 0, 1); c3 = c0 ^ c1 ^ c2 ^ tt(code, 1, 1); return c0, c1, c2, c3

def brute(circ):
    coins = [i for i, n in enumerate(circ) if n[0] == "coin"]; acc = 0
    for bits in itertools.product((0, 1), repeat=len(coins)):
        val = {}
        for c, b in zip(coins, bits): val[c] = b
        for i, n in enumerate(circ):
            if n[0] == "gate": val[i] = tt(n[3], val[n[1]], val[n[2]])
        acc += val[len(circ) - 1]
    return Fr(acc, 2 ** len(coins))
def h_tree(circ):
    uses = [0] * len(circ)
    for n in circ:
        if n[0] == "gate": uses[n[1]] += 1; uses[n[2]] += 1
    splits = [i for i in range(len(circ)) if uses[i] >= 2]
    def p1(v, known, top):
        """Pr[v = 1] given revealed split values; 'top' is the vertex being defined (not looked up)."""
        if v in known and v != top: return Fr(known[v])
        n = circ[v]
        if n[0] == "coin": return Fr(1, 2)
        pa = p1(n[1], known, None); pb = p1(n[2], known, None)
        return sum((pa if x else 1 - pa) * (pb if y else 1 - pb) for x in (0, 1) for y in (0, 1) if tt(n[3], x, y))
    def rec(j, known):
        if j == len(splits): return p1(len(circ) - 1, known, len(circ) - 1 if (len(circ) - 1) not in known else None)
        v = splits[j]; p = p1(v, known, v); tot = Fr(0)
        for val, mass in ((1, p), (0, 1 - p)):
            if mass:
                known[v] = val; tot += mass * rec(j + 1, known); del known[v]
        return tot
    return rec(0, {}), len(splits)
def k_tree(circ):
    ncoins = sum(1 for n in circ if n[0] == "coin"); cid = {}; c = 0
    for i, n in enumerate(circ):
        if n[0] == "coin": cid[i] = c; c += 1
    maxdepth = 0; leaves = set()
    def norm(f, subst):
        mask, const = f
        for piv, (m2, c2) in subst.items():
            if (mask >> piv) & 1: mask ^= (1 << piv) ^ m2; const ^= c2
        return mask, const
    def rec(i, wires, subst, depth):
        nonlocal maxdepth
        if i == len(circ):
            maxdepth = max(maxdepth, depth); mask, const = norm(wires[-1], subst); p = Fr(const) if mask == 0 else Fr(1, 2); leaves.add(p); return p
        n = circ[i]
        if n[0] == "coin": return rec(i + 1, wires + [(1 << cid[i], 0)], subst, depth)
        c0, c1, c2, c3 = anf(n[3]); a = norm(wires[n[1]], subst); b = norm(wires[n[2]], subst)
        lin = (a[0] * c1 ^ b[0] * c2, c0 ^ (a[1] & c1) ^ (b[1] & c2))
        if not c3: return rec(i + 1, wires + [lin], subst, depth)
        if a[0] == 0: prod = (b[0] * a[1], b[1] & a[1])
        elif b[0] == 0: prod = (a[0] * b[1], a[1] & b[1])
        else:
            tot = Fr(0)
            for beta in (0, 1):
                piv = a[0].bit_length() - 1; s2 = {q: norm(e, {piv: (a[0] ^ (1 << piv), a[1] ^ beta)}) for q, e in subst.items()}; s2[piv] = (a[0] ^ (1 << piv), a[1] ^ beta)
                b2 = norm(b, s2); prod = (b2[0] * beta, b2[1] & beta); lin2 = norm(lin, s2)
                tot += Fr(1, 2) * rec(i + 1, wires + [(lin2[0] ^ prod[0], lin2[1] ^ prod[1])], s2, depth + 1)
            return tot
        return rec(i + 1, wires + [(lin[0] ^ prod[0], lin[1] ^ prod[1])], subst, depth)
    return rec(0, [], {}, 0), maxdepth, leaves

cnt = 0; tight = 0
for trial in range(1500):
    circ = rand_circuit(random.randint(1, 9), random.randint(1, 14)); r = sum(1 for n in circ if n[0] == "coin"); g = len(circ) - r
    if g == 0: continue
    uses = [0] * len(circ)
    for n in circ:
        if n[0] == "gate": uses[n[1]] += 1; uses[n[2]] += 1
    h = sum(1 for u in uses if u >= 2); k = sum(1 for n in circ if n[0] == "gate" and anf(n[3])[3])
    assert h <= g + 1 - r and min(r, h) <= (g + 1) / 2; tight += h == g + 1 - r
    exact = brute(circ); ph, dh = h_tree(circ); pk, dk, leaves = k_tree(circ)
    assert ph == exact and pk == exact and dh == h and dk <= k and leaves <= {Fr(0), Fr(1, 2), Fr(1)}; cnt += 1
print(f"C1-C2: {cnt} random trimmed circuits (up to 9 coins, 14 gates): h <= g + 1 - r (equality in {tight}); the h-tree and the k-tree give the exact acceptance probability (equal to brute force, as fractions); depth <= h and <= k; all k-leaves in {{0, 1/2, 1}}")

def rand_tree(depth):
    if depth == 0 or random.random() < 0.15: return ("leaf", Fr(random.choice((0, 0, 0, 1, 1)), 1) if random.random() < 0.7 else Fr(random.randint(0, 8), 8))
    return ("node", Fr(random.randint(0, 16), 16), rand_tree(depth - 1), rand_tree(depth - 1))
def leaves_of(t, lo, hi, out):
    if t[0] == "leaf":
        if hi > lo: out.append((lo, hi, t[1]))
        return
    mid = lo + (hi - lo) * t[1]; leaves_of(t[2], lo, mid, out); leaves_of(t[3], mid, hi, out)
def decode(t, x):
    lo, hi = Fr(0), Fr(1)
    while t[0] == "node":
        mid = lo + (hi - lo) * t[1]
        if x < mid: t, hi = t[2], mid
        else: t, lo = t[3], mid
    return t[1]
cnt = 0; worst = 0.0
for trial in range(300):
    t = rand_tree(6); lv = []; leaves_of(t, Fr(0), Fr(1), lv); exact = sum((hi - lo) * p for lo, hi, p in lv); G = random.choice((8, 10, 12))
    pts = [Fr(2 * i + 1, 2 ** (G + 1)) for i in range(2 ** G)]; vals = [decode(t, x) for x in pts]; gm = sum(vals) / len(vals)
    assert abs(gm - exact) <= Fr(len(lv), 2 ** G); worst = max(worst, float(abs(gm - exact) * 2 ** G / len(lv)))
    for x in random.sample(pts, 20): assert decode(t, x) == next(p for lo, hi, p in lv if lo <= x < hi)
    b = G // 2; blocks = [sum(vals[j * 2 ** b:(j + 1) * 2 ** b]) / 2 ** b for j in range(2 ** (G - b))]
    assert sum(1 for m_ in blocks if m_ >= Fr(1, 2)) <= 2 * gm * len(blocks); cnt += 1
print(f"C3: {cnt} random probability trees: |grid mean - exact mean| <= (number of leaves)/2^G (largest ratio {worst:.3f}); top-down decoding with exact dyadic endpoints agrees with interval lookup; blocks with mean >= 1/2 are at most a 2*(grid mean) fraction")

print("C4")
for lg in (10, 14, 20):
    n = 2 ** lg
    for A in (10, 30):
        b = n - A * lg; u = n - 4 * lg; depth = u + 2 * b - 4 * lg
        print(f"  n = 2^{lg}, A_c = {A}: b = n - {A * lg}, u = n - {4 * lg}; depth allowed = 3n - {3 * n - depth} = 3n - {(3 * n - depth) / lg:.0f} log2 n; conditional error 2^(u-n) = n^-4; grid error <= n^-4; failing blocks <= 4 n^-4 per circuit, union over n + 3: {4 * (n + 3) / n ** 4:.2e}; gates covered g <= 6n - {2 * (3 * n - depth) + 1}")
