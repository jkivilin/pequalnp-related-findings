#!/usr/bin/env python3
"""Exact small checks for the history predictor (project 117).

A side is a 0/1 pass matrix P[row][tape].  A history of length t: rows w_1..w_t and blocks
B_1..B_t (each a tuple of L tapes, repetitions allowed) with
  - w_i passes every tape of B_j for j < i,
  - B_i rejects each w_j, j <= i, on at least half of its tapes.
F_t: a history of length t exists.  E_t: some history of length t has a further row passing all
its blocks.
Part 1, brute force over random small matrices:
  a. F_(t+1) implies E_t; E_t implies F_t;
  b. if the side has a perfect row (all ones) then E_t = F_t;
  c. the tag rule (accept the suspected NO side b on E_t, the other side on F_t) never accepts
     only b, and accepts only the other side exactly when F_t and not E_t;
  d. triangularity: the largest history length is at most the rank of the rejection matrix.
Part 2, the sampling step with the stated constants: for T = 2^e and L = 36*ceil(log2(2T)),
T * P[Bin(L, 2/3) < L/2] < 1 (exact rational arithmetic), so a random block rejects all of at
most T rows of density <= 1/3 on at least half of its tapes with positive probability.
Part 3, listing tapes: 2^w / 3^(w+1) < 1 for all w."""
import itertools, random
from fractions import Fraction as Fr
from math import comb

def rank(M):
    M = [[Fr(x) for x in r] for r in M]; rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(rk + 1, len(M)):
            if M[i][c] != 0:
                q = M[i][c] / M[rk][c]
                M[i] = [a - q * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk

def analyse(P, L, tmax):
    R, Z = len(P), len(P[0])
    blocks = list(itertools.combinations_with_replacement(range(Z), L))
    passes = lambda w, B: all(P[w][z] for z in B)
    rej = lambda w, B: 2 * sum(1 - P[w][z] for z in B) >= L
    F = [False] * (tmax + 2); E = [False] * (tmax + 2)
    F[0] = True; E[0] = True                      # the empty history; any row extends it
    level = [((), ())]                            # histories as (rows, blocks)
    for t in range(1, tmax + 2):
        nxt = set()
        for rows, bl in level:
            for w in range(R):
                if w in rows or not all(passes(w, B) for B in bl): continue
                for B in blocks:
                    if all(rej(x, B) for x in rows + (w,)):
                        nxt.add((rows + (w,), bl + (B,)))
        if not nxt: break
        F[t] = True
        E[t] = any(any(all(passes(w, B) for B in bl) for w in range(R)) for rows, bl in nxt)
        level = list(nxt)[:400]                   # cap the frontier; E, F stay lower bounds
        full = len(nxt) <= 400
        if not full: return None
    return F, E

random.seed(2)
done = 0; skipped = 0; maxlen = 0
for trial in range(4000):
    R = random.randint(2, 4); Z = random.randint(2, 4); L = random.choice([1, 2])
    P = [[int(random.random() < random.choice([0.2, 0.5, 0.8])) for _ in range(Z)] for _ in range(R)]
    if random.random() < 0.4: P[0] = [1] * Z      # a perfect row
    res = analyse(P, L, R)
    if res is None: skipped += 1; continue
    F, E = res
    tstar = max(t for t in range(len(F)) if F[t])
    maxlen = max(maxlen, tstar)
    perfect = any(all(r) for r in P)
    for t in range(R + 1):
        if F[t + 1]: assert E[t]
        if E[t]: assert F[t]
        if perfect and F[t]: assert E[t]
        acc_b, acc_other = E[t], F[t]
        assert not (acc_b and not acc_other)
        if perfect: assert acc_b == acc_other     # never a prediction against a YES side
    rejm = [[1 - x for x in r] for r in P]
    assert tstar <= rank(rejm)
    done += 1
print(f"part 1: {done} random pass matrices (rows, tapes <= 4; L = 1, 2), {skipped} skipped for "
      f"size: all four facts hold; longest history seen {maxlen}")

for e in range(1, 257):
    T = 2 ** e; L = 36 * (e + 1)
    tail = sum(Fr(comb(L, k) * 2 ** k, 3 ** L) for k in range((L + 1) // 2))   # k rejections < L/2
    assert T * tail < 1, e
print("part 2: T * P[Bin(L, 2/3) < L/2] < 1 for T = 2^e, e = 1..256, L = 36(e + 1)")
assert all(Fr(2 ** w, 3 ** (w + 1)) < 1 for w in range(0, 2000))
print("part 3: 2^w / 3^(w+1) < 1 for w < 2000")
