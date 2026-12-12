#!/usr/bin/env python3
"""Exact checks for project 127 (avoidance with parity gates).

F = GF(2^k); a tape of r = s*k bits is s field elements.  The list
    H(k, s) = {(y, a*y, a^2*y, ..., a^(s-1)*y) : a, y in F}.
Part 1.  Claim: H(k, s) meets every affine subspace of codimension w of F_2^r whenever
(2^w - 1)(s - 1) < 2^k.  Checked for ALL subspaces (all w-dimensional row spaces, all right
hand sides) for small (k, s, w), and on random ones for larger cases.
Part 2.  The quadric.  For s >= 3 every point of H satisfies x0*x2 = x1^2 in F, which is k
quadratic equations over F_2.  f = q_1 OR q_2 (two coordinates of x0*x2 + x1^2) has density
exactly 3/4 and vanishes on H.  Checked exactly, with the number of AND-of-parities gates.
Part 3.  Inner product q(x) = x1x2 + x3x4 + ... on 2t bits: the largest affine subspace inside
{q = 1}.  Exhaustive for t = 2, 3."""
import itertools, random

IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}
def mk(m):
    def mul(a, b):
        r = 0
        for i in range(m):
            if (b >> i) & 1: r ^= a << i
        for i in range(2 * m - 2, m - 1, -1):
            if (r >> i) & 1: r ^= IRR[m] << (i - m)
        return r
    return mul
par = lambda v: bin(v).count("1") & 1

def build(k, s):
    mul = mk(k); H = set()
    for a in range(1 << k):
        for y in range(1 << k):
            h, p = 0, y
            for j in range(s):
                h |= p << (j * k); p = mul(p, a)
            H.add(h)
    return H

def rref(vs, r):
    basis = []
    for v in vs:
        for b in basis:
            if v & (b & -b): v ^= b
        if v:
            low = v & -v
            basis = [b ^ v if b & low else b for b in basis]
            basis.append(v)
    return tuple(sorted(basis))

def hits_all(H, rows):
    w = len(rows); seen = set()
    for h in H:
        seen.add(sum(par(h & m) << i for i, m in enumerate(rows)))
        if len(seen) == 1 << w: return True
    return False

print("Part 1")
for k, s, w, mode in ((2, 2, 1, "all"), (2, 2, 2, "all"), (3, 2, 2, "all"), (3, 2, 3, "all"),
                      (2, 3, 1, "all"), (3, 3, 2, "all"), (4, 2, 4, 4000), (4, 3, 3, 4000),
                      (5, 3, 4, 2000), (5, 4, 3, 2000)):
    r = s * k
    assert ((1 << w) - 1) * (s - 1) < (1 << k)
    H = build(k, s)
    if mode == "all":
        spaces = {rref(c, r) for c in itertools.combinations(range(1, 1 << r), w)}
        spaces = {b for b in spaces if len(b) == w}
    else:
        random.seed(k * 100 + s * 10 + w); spaces = set()
        while len(spaces) < mode:
            b = rref([random.randrange(1, 1 << r) for _ in range(w)], r)
            if len(b) == w: spaces.add(b)
    bad = sum(1 for b in spaces if not hits_all(H, b))
    print(f"  k = {k}, s = {s}, r = {r}, w = {w}: |H| = {len(H)}; "
          f"{'all ' if mode == 'all' else 'random '}{len(spaces)} row spaces, every right hand side: "
          f"{'all hit' if bad == 0 else str(bad) + ' MISSED'}")
    assert bad == 0
# where the condition fails the list can miss
for k, s, w in ((2, 3, 2), (2, 2, 3)):
    r = s * k; H = build(k, s)
    spaces = {rref(c, r) for c in itertools.combinations(range(1, 1 << r), w)}
    spaces = {b for b in spaces if len(b) == w}
    bad = sum(1 for b in spaces if not hits_all(H, b))
    print(f"  outside the condition, k = {k}, s = {s}, w = {w}: {bad} of {len(spaces)} row spaces have a missed coset")

print("Part 2")
for k in (3, 4):
    s = 3; mul = mk(k); H = build(k, s); mask = (1 << k) - 1
    def Q(x):
        x0, x1, x2 = x & mask, (x >> k) & mask, (x >> 2 * k) & mask
        return mul(x0, x2) ^ mul(x1, x1)
    assert all(Q(h) == 0 for h in H)
    f = lambda x: 1 if Q(x) & 3 else 0
    dens = sum(f(x) for x in range(1 << (3 * k)))
    assert 4 * dens == 3 * (1 << (3 * k)) and not any(f(h) for h in H)
    g = k * k + 1                                  # gates of one q_i: k^2 bilinear terms, one parity
    print(f"  k = {k}: x0*x2 = x1^2 on all {len(H)} points of H; f = q_1 OR q_2 has density exactly 3/4 "
          f"and is 0 on H; at most {g * g + 2 * g} gates of codimension at most 4")

print("Part 3")
for t in (2, 3):
    r = 2 * t
    q = [par(sum(((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1) for i in range(t))) for x in range(1 << r)]
    best = -1
    for dim in range(r, -1, -1):
        w = r - dim; found = False
        spaces = {rref(c, r) for c in itertools.combinations(range(1, 1 << r), w)} if w else {()}
        for b in spaces:
            if len(b) != w: continue
            cos = {}
            for x in range(1 << r):
                key = sum(par(x & m) << i for i, m in enumerate(b))
                cos[key] = cos.get(key, 1) & q[x]
            if any(cos.values()): found = True; break
        if found: best = dim; break
    print(f"  inner product on {r} bits: the largest affine subspace inside {{q = 1}} has dimension {best} (t - 1 = {t - 1})")
