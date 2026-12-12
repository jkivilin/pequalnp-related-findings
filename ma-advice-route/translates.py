#!/usr/bin/env python3
"""Exact small checks for project 122 (translated samples).

H is a multiset of r-bit tapes, R a rejection set.
1. Averaging: sum over all shifts a of |R ∩ (H xor a)| (with multiplicity) = |H| * |R|.  Hence if
   |R| >= (2/3) 2^r some translate is rejected on >= 2/3 of its tapes, and if R ∩ H is empty
   while every translate is rejected on < 1/2, then |R| < 2^r / 2.
2. A translate of a k-wise independent multiset is k-wise independent (here: linear codes with
   dual distance > k, checked directly on all k-subsets of coordinates).
3. Linear H and parities: if H is a proper linear subspace and u is a nonzero vector orthogonal
   to it, the parity <u, x> vanishes on H and is identically 1 on half of the cosets.  So the
   translate condition fails for any class containing that parity.
4. Translate indicators: for H with H ∩ (H xor a0) empty, the indicator of H xor a0 vanishes on
   H and rejects all of the translate by a0."""
import itertools, random
random.seed(8)
def kwise(H, r, k):
    n = len(H)
    for pos in itertools.combinations(range(r), k):
        cnt = {}
        for x in H:
            key = tuple((x >> p) & 1 for p in pos); cnt[key] = cnt.get(key, 0) + 1
        if len(cnt) != 1 << k or any(c * (1 << k) != n for c in cnt.values()): return False
    return True
c1 = 0
for trial in range(2000):
    r = random.randint(2, 6)
    H = [random.getrandbits(r) for _ in range(random.randint(1, 8))]
    R = {x for x in range(1 << r) if random.random() < random.choice([0.1, 0.5, 0.7, 0.9])}
    tot = sum(sum(1 for h in H if (h ^ a) in R) for a in range(1 << r))
    assert tot == len(H) * len(R)
    best = max(sum(1 for h in H if (h ^ a) in R) for a in range(1 << r))
    if 3 * len(R) >= 2 * (1 << r): assert 3 * best >= 2 * len(H)
    if not any(h in R for h in H) and 2 * best < len(H): assert 2 * len(R) < (1 << r)
    c1 += 1
print(f"1. averaging identity and its two consequences: {c1} random (H, R) pairs")
c2 = 0
for r, k in ((5, 2), (6, 2), (6, 3), (7, 3)):
    for trial in range(200):
        m = random.randint(k + 1, r)
        gens = [random.getrandbits(r) for _ in range(m)]
        H = []
        for coef in range(1 << m):
            x = 0
            for i in range(m):
                if coef >> i & 1: x ^= gens[i]
            H.append(x)
        if kwise(H, r, k):
            for a in random.sample(range(1 << r), 5):
                assert kwise([h ^ a for h in H], r, k)
            c2 += 1
print(f"2. {c2} k-wise independent linear multisets: all sampled translates are k-wise independent")
c3 = 0
for trial in range(500):
    r = random.randint(3, 7); m = random.randint(1, r - 1)
    gens = [random.getrandbits(r) for _ in range(m)]
    span = {0}
    for g in gens: span |= {x ^ g for x in span}
    us = [u for u in range(1, 1 << r) if all(bin(u & g).count("1") % 2 == 0 for g in gens)]
    u = random.choice(us)
    par = lambda x: bin(u & x).count("1") & 1
    assert all(par(x) == 0 for x in span)
    a = next(a for a in range(1 << r) if par(a) == 1)
    assert all(par(x ^ a) == 1 for x in span)
    c3 += 1
print(f"3. {c3} random proper subspaces: an orthogonal parity is 0 on H and 1 on a whole coset")
c4 = 0
for trial in range(500):
    r = random.randint(3, 7)
    H = set(random.sample(range(1 << r), random.randint(1, (1 << r) // 4)))
    a0 = next((a for a in range(1, 1 << r) if not (H & {h ^ a for h in H})), None)
    if a0 is None: continue
    T = {h ^ a0 for h in H}
    assert not (H & T) and all((h ^ a0) in T for h in H); c4 += 1
print(f"4. {c4} random sets with a disjoint translate: its indicator defeats the translate condition")
