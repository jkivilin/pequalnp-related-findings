#!/usr/bin/env python3
"""Exact small checks for project 120.

Part 1 (reversed test).  A side is a 0/1 pass matrix; a filter is a subset of rows.  F_t and E_t
are computed over filtered rows only (history rows and the survivor).  Tag (b, filter, t):
accept b on E_t, accept the other side on F_(t+1).
Checked by brute force on random small matrices and random filters:
  a. F_(t+1) implies E_t (so "only the other side accepts" never happens);
  b. on a side all of whose rows pass at most 1/3 of the tapes, with block size L and T chosen
     so that a rejecting block always exists (here: every row rejects every tape of some fixed
     block, a deterministic stand-in for the sampling step), E_t implies F_(t+1): no prediction
     against a NO side;
  c. if the filter keeps a perfect row and the longest history has length t* then E_(t*) holds
     and F_(t*+1) fails: the tag (b, filter, t*) predicts b; all history rows are imperfect.
Part 2 (rank).  Rows are GF(2) polynomials of degree <= d in r coin bits.  Checked: the longest
history is at most the GF(2)-rank of the rejection matrix, which is at most
sum_{i <= d} C(r, i)."""
import itertools, random
from math import comb

def histories(P, rows, L, tmax):
    Z = len(P[0])
    blocks = list(itertools.combinations_with_replacement(range(Z), L))
    passes = lambda w, B: all(P[w][z] for z in B)
    rej = lambda w, B: 2 * sum(1 - P[w][z] for z in B) >= L
    F = [True]; E = [bool(rows)]
    level = [((), ())]
    for t in range(1, tmax + 2):
        nxt = set()
        for rs, bl in level:
            for w in rows:
                if w in rs or not all(passes(w, B) for B in bl): continue
                for B in blocks:
                    if all(rej(x, B) for x in rs + (w,)):
                        nxt.add((rs + (w,), bl + (B,)))
        if not nxt: break
        F.append(True)
        E.append(any(any(all(passes(w, B) for B in bl) for w in rows) for rs, bl in nxt))
        if len(nxt) > 600: return None
        level = list(nxt)
    F.append(False); E.append(False)
    return F, E

random.seed(4)
done = pred = 0
for trial in range(3000):
    R = random.randint(2, 4); Z = random.randint(2, 4); L = random.choice([1, 2])
    P = [[int(random.random() < random.choice([0.2, 0.5, 0.8])) for _ in range(Z)] for _ in range(R)]
    kind = random.choice(["yes", "no", "any"])
    if kind == "yes": P[0] = [1] * Z
    if kind == "no":
        for row in P: row[0] = 0                 # tape 0 rejects every row: block (0,..,0) works
    rows = tuple(w for w in range(R) if random.random() < 0.7)
    res = histories(P, rows, L, R)
    if res is None: continue
    F, E = res
    for t in range(len(F) - 1):
        if F[t + 1]: assert E[t]                                         # a
        if kind == "no" and E[t]: assert F[t + 1]                        # b
    if kind == "yes" and 0 in rows:
        tstar = max(t for t in range(len(F)) if F[t])
        assert E[tstar] and not F[tstar + 1]                             # c
        pred += 1
    done += 1
print(f"part 1: {done} random (matrix, filter) cases: F_(t+1) => E_t always; no prediction "
      f"against an all-sparse side; {pred} cases with a kept perfect row all predict at the last t")

def gf2rank(rows):
    rows = list(rows); rk = 0
    while rows:
        p = rows.pop()
        if p:
            rk += 1; low = p & -p
            rows = [x ^ p if x & low else x for x in rows]
    return rk
cases = 0
for trial in range(1500):
    r = random.choice([3, 4]); d = random.choice([1, 2]); R = random.randint(2, 4); L = random.choice([1, 2])
    monos = [m for k in range(d + 1) for m in itertools.combinations(range(r), k)]
    P = []
    for _ in range(R):
        coef = [m for m in monos if random.random() < 0.5]
        P.append([sum(all((z >> i) & 1 for i in m) for m in coef) & 1 for z in range(1 << r)])
    res = histories(P, tuple(range(R)), L, R)
    if res is None: continue
    F, E = res
    tstar = max(t for t in range(len(F)) if F[t])
    rk = gf2rank([sum((1 - P[w][z]) << z for z in range(1 << r)) for w in range(R)])
    assert tstar <= rk <= sum(comb(r, i) for i in range(d + 1))
    cases += 1
print(f"part 2: {cases} random degree-<=2 polynomial verifiers on 3 or 4 coins: "
      f"longest history <= GF(2) rank of the rejection matrix <= sum C(r, i)")
