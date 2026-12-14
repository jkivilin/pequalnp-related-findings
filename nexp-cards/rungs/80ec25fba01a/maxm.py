#!/usr/bin/env python3
"""Project 270 rung 25, card 80ec25fba01a (self-contained; python3 -I maxm.py).
m tests and m columns; the target of column j is t_j = ([j <= i])_{i<m}.  K shared answer vectors; column j may use a
vector within Hamming distance e of t_j.
(A) no further condition: largest m for which K vectors can serve all columns.  Claim: K(2e+1).
(B) the chosen vector must also be 0 at every test i < j (the verifier is false there): Claim: K(e+1).
Exhaustive over all sets of K vectors (K = 1, 2, 3 where feasible)."""
import itertools
def served(m, e, restricted):
    out = []
    for v in range(1 << m):
        mask = 0
        for j in range(m):
            t = ((1 << m) - 1) ^ ((1 << j) - 1)                 # bits j..m-1
            if bin(v ^ t).count("1") <= e and (not restricted or v & ((1 << j) - 1) == 0): mask |= 1 << j
        out.append(mask)
    return set(out)
def can_cover(m, K, e, restricted):
    S = served(m, e, restricted); full = (1 << m) - 1
    if K == 1: return full in S
    if K == 2: return any((full & ~a) & ~b == 0 for a in S for b in S) if len(S) < 4000 else any(any((full ^ a) & ~b == 0 for b in S) for a in S)
    Sl = [a for a in S if not any(a != b and a & ~b == 0 for b in S)]   # maximal masks only
    return any(a | b | c == full for a, b, c in itertools.combinations_with_replacement(Sl, 3))
for restricted, name, f in ((False, "(A) unrestricted", lambda K, e: K * (2 * e + 1)), (True, "(B) zero below the column", lambda K, e: K * (e + 1))):
    rows = []
    for K, e in ((1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 1)):
        claim = f(K, e)
        if claim + 1 > 13: continue
        ok = can_cover(claim, K, e, restricted); over = can_cover(claim + 1, K, e, restricted)
        rows.append(f"K={K},e={e}: m={claim} {'possible' if ok else 'IMPOSSIBLE'}, m={claim+1} {'POSSIBLE' if over else 'impossible'}")
    print(name + ": claimed maximum " + ("K(2e+1)" if not restricted else "K(e+1)")); print("   " + "\n   ".join(rows))
