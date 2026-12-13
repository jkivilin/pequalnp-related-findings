#!/usr/bin/env python3
"""Project 268, card 4c343f9fd7f0 (self-contained): the explicit counterexample to injectivity when the forbidden
shifts are only those in E (not the differences E - E).  Group Z, E = {0, 1}, h = 1, sequence x = (5, 4)."""
E = (0, 1); h = 1; x = [5, 4]
import itertools
def forbidden(n, shifts):
    out = set()
    for s in shifts:
        for kp in range(0, h + 1):
            for P in itertools.combinations(range(n), kp):
                for kq in range(0, h):                     # fewer than h terms
                    for Q in itertools.combinations(range(n), kq):
                        out.add(s + sum(x[i] for i in P) - sum(x[j] for j in Q))
    return out
assert all(x[n] not in forbidden(n, E) for n in range(len(x))), "the sequence must be legal for shifts in E"
sums = {}
for k in range(0, h + 1):
    for S in itertools.combinations(range(len(x)), k):
        for s in E: sums.setdefault(s + sum(x[i] for i in S), []).append((S, s))
coll = {v: w for v, w in sums.items() if len(w) > 1}
print("legal for shifts in E:", True, "; collisions of shifted sums:", coll)
D = sorted({a - b for a in E for b in E})
print("legal for shifts in E - E =", D, ":", all(x[n] not in forbidden(n, D) for n in range(len(x))))
