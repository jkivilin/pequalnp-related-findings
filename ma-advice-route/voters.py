#!/usr/bin/env python3
"""Project 196 (post 20347322): exact checks of the entropy fact and the shared-key library.

V1  Entropy fact, exhaustively: Z uniform on U = {x in F_2^b : |x| <= k}, b = 2k+1 = 3, 5, 7.  For every
    subspace of observations (every linear P up to row operations): H(PZ) >= r (b-1)/b.  The minimum
    slack per rank is reported.
V2  Submodularity on the subspace lattice: H(W1 + W2) + H(W1 n W2) <= H(W1) + H(W2) for all pairs of
    subspaces (b = 3, 5 all pairs; b = 7 sampled).
V3  The last voter: with words v_i and the last word sum_i v_i + k*1, the last voter is right on every row
    with exactly k errors among the first b, and every row with at most k errors among the first b has
    at most k errors among all b + 1.  All rows, b = 3, 5, 7.
V4  Conditional law: for key tuples whose difference has left kernel of rank r, the second error row
    is uniform on the coset {P e' = P e}, independently of the first; exact over all M rows (b = 3, d = 4).
V5  Toy library, b = 3, q = 4, d = 4, 5: X (key tuples with uniform histogram on U) computed exactly over
    all 2^(3d) tuples for random M, shifts and labels; mean against mu = 2^(bd) p; E X^2 / mu^2; how often X > 0;
    and for a successful tuple all four voters have at most one error on each row."""
import itertools, random
from math import log2, comb, factorial
from fractions import Fraction as Fr
random.seed(196)
par = lambda x: bin(x).count("1") & 1
def subspaces(b):
    """all subspaces of F_2^b as sorted tuples of an echelon basis"""
    out = {()}; frontier = [()]
    while frontier:
        new = []
        for basis in frontier:
            span = {0}
            for v in basis: span |= {x ^ v for x in span}
            for v in range(1, 1 << b):
                if v in span: continue
                bs = list(basis) + [v]; red = []
                for x in bs:
                    for y in red: x = min(x, x ^ y)
                    if x: red.append(x)
                # canonical: full reduction
                red.sort(reverse=True)
                for i in range(len(red)):
                    for j in range(len(red)):
                        if i != j and red[j] ^ red[i] < red[j]: red[j] ^= red[i]
                key = tuple(sorted(red))
                if key not in out: out.add(key); new.append(key)
        frontier = new
    return sorted(out, key=lambda t: (len(t), t))
def entropy(basis, U):
    cnt = {}
    for z in U:
        key = tuple(par(v & z) for v in basis); cnt[key] = cnt.get(key, 0) + 1
    n = len(U); return -sum(c / n * log2(c / n) for c in cnt.values())

print("V1")
SUB = {}; ENT = {}
for b in (3, 5, 7):
    k = b // 2; U = [x for x in range(1 << b) if bin(x).count("1") <= k]; subs = subspaces(b); SUB[b] = subs
    slack = {}
    for S in subs:
        h = entropy(S, U); ENT[(b, S)] = h; r = len(S); sl = h - r * (b - 1) / b; assert sl >= -1e-12
        slack[r] = min(slack.get(r, 9e9), sl)
    print(f"  b = {b}: {len(subs)} subspaces; least slack H(PZ) - r(b-1)/b by rank: " + ", ".join(f"r={r}: {slack[r]:.4f}" for r in sorted(slack)))

print("V2")
def span_of(basis):
    s = {0}
    for v in basis: s |= {x ^ v for x in s}
    return s
def canon(vs):
    red = []
    for x in vs:
        for y in red: x = min(x, x ^ y)
        if x: red.append(x)
    red.sort(reverse=True)
    for i in range(len(red)):
        for j in range(len(red)):
            if i != j and red[j] ^ red[i] < red[j]: red[j] ^= red[i]
    return tuple(sorted(red))
for b in (3, 5, 7):
    subs = SUB[b]; spans = {S: span_of(S) for S in subs}; cnt = 0; tight = 0
    pairs = itertools.product(subs, subs) if b < 7 else ((random.choice(subs), random.choice(subs)) for _ in range(20000))
    for S1, S2 in pairs:
        plus = canon(list(S1) + list(S2)); inter = canon(sorted(spans[S1] & spans[S2]))
        lhs = ENT[(b, plus)] + ENT[(b, inter)]; rhs = ENT[(b, S1)] + ENT[(b, S2)]; assert lhs <= rhs + 1e-9; cnt += 1; tight += abs(lhs - rhs) < 1e-9
    print(f"  b = {b}: {cnt} pairs of subspaces{' (sampled)' if b == 7 else ''}: H(W1 + W2) + H(W1 n W2) <= H(W1) + H(W2) (equality in {tight})")

print("V3")
for b in (3, 5, 7):
    k = b // 2
    for e in range(1 << b):                                      # error pattern of the first b voters on a row
        w = bin(e).count("1"); last_err = (w + k) & 1            # the last voter's bit is sum v_i + k = (sum e_i + label) + k
        if w == k: assert last_err == 0
        if w <= k: assert w + last_err <= k
print("  b = 3, 5, 7, every error pattern of the first b voters: the last voter is right when exactly k err, and a row with at most k errors keeps at most k errors among all b + 1")

print("V4")
b, d = 3, 4; cnt = 0
for trial in range(40):
    K = [random.getrandbits(d) for _ in range(b)]; K2 = [random.getrandbits(d) for _ in range(b)]
    if trial % 2: K2 = [K[0] ^ random.getrandbits(d), K[1], K[2]] if trial % 4 == 1 else [K[0] ^ 5, K[1] ^ 5, K[2]]
    delta = [x ^ y for x, y in zip(K, K2)]
    kern = [c for c in range(1 << b) if not __import__("functools").reduce(lambda a2, i: a2 ^ (delta[i] if (c >> i) & 1 else 0), range(b), 0)]
    joint = {}
    for mrow in range(1 << d):
        for z in range(1 << b):
            e1 = sum((par(mrow & K[i]) ^ ((z >> i) & 1)) << i for i in range(b)); e2 = sum((par(mrow & K2[i]) ^ ((z >> i) & 1)) << i for i in range(b))
            joint[(e1, e2)] = joint.get((e1, e2), 0) + 1
    for e1 in range(1 << b):
        row = {e2: c for (x, e2), c in joint.items() if x == e1}
        coset = {e2 for e2 in range(1 << b) if all(par(c & (e1 ^ e2)) == 0 for c in kern)}
        assert set(row) == coset and len(set(row.values())) == 1
    cnt += 1
print(f"  {cnt} pairs of key tuples (b = 3, d = 4; deficiencies 0 to 3): given the first error row, the second is uniform on the coset fixed by the left-kernel observations")

print("V5")
b, k, q, m = 3, 1, 4, 4; U = [0, 1, 2, 4]
p = Fr(factorial(q) // (factorial(q // m) ** m), 2 ** (b * q))
for d in (4, 5):
    Xs = []; okvoters = 0
    for trial in range(60 if d == 4 else 12):
        M = [random.getrandbits(d) for _ in range(q)]; z = [[random.randrange(2) for _ in range(q)] for _ in range(b)]; lab = [random.randrange(2) for _ in range(q)]
        words = [[sum(par(M[row] & a) << row for row in range(q)) for a in range(1 << d)]]            # M a for all keys, as q-bit words
        zw = [sum(z[i][row] << row for row in range(q)) for i in range(b)]; lw = sum(lab[row] << row for row in range(q))
        X = 0; example = None
        for a in itertools.product(range(1 << d), repeat=b):
            errs = [words[0][a[i]] ^ zw[i] ^ lw for i in range(b)]
            rows = [sum(((errs[i] >> row) & 1) << i for i in range(b)) for row in range(q)]
            if sorted(rows) == sorted(U): X += 1; example = example or a
        Xs.append(X)
        if example:
            a = example; v = [words[0][a[i]] ^ zw[i] for i in range(b)]; last = v[0] ^ v[1] ^ v[2] ^ ((1 << q) - 1 if k % 2 else 0)
            assert last == words[0][a[0] ^ a[1] ^ a[2]] ^ zw[0] ^ zw[1] ^ zw[2] ^ ((1 << q) - 1 if k % 2 else 0)
            for row in range(q):
                wrong = sum(((x >> row) & 1) != lab[row] for x in v + [last]); assert wrong <= k
            okvoters += 1
    mu = float(2 ** (b * d) * p); mean = sum(Xs) / len(Xs); m2 = sum(x * x for x in Xs) / len(Xs)
    print(f"  q = 4, d = {d}: mu = 2^(bd) p = {mu:.1f}; over {len(Xs)} random (M, shifts, labels): mean X = {mean:.1f}, E X^2 / mu^2 = {m2 / mu ** 2:.3f}, X > 0 in {sum(1 for x in Xs if x)} runs; "
          f"in {okvoters} runs a successful tuple was checked: all four voters have at most one error on every row")
