#!/usr/bin/env python3
"""Project 268, card 2ea9fdff6492 (self-contained): exhaustive check of the blocked lazy walk for small L.
A walk starts at 0 and makes L steps, each "stay" or "+1".  At each (site, time) at most one of the two moves may be
blocked.  Claim: with fewer than L blocked moves both parities of the endpoint stay attainable; with L blocks the
endpoint can be forced (block "+1" at site 0 at every time).  The script enumerates all block patterns with at most
L - 1 blocks on the relevant cells (sites 0..t at time t) for L <= 5 and confirms both parities are reachable, and
checks the forcing pattern with L blocks."""
import itertools
def reach(L, blocks):
    R = {0}
    for t in range(L):
        N = set()
        for s in R:
            if (s, t, 0) not in blocks: N.add(s)
            if (s, t, 1) not in blocks: N.add(s + 1)
        R = N
    return R
for L in range(1, 6):
    cells = [(s, t) for t in range(L) for s in range(t + 1)]; count = 0
    for k in range(0, L):
        for chosen in itertools.combinations(cells, k):
            for dirs in itertools.product((0, 1), repeat=k):
                blocks = {(s, t, dr) for (s, t), dr in zip(chosen, dirs)}
                R = reach(L, blocks); count += 1
                assert any(x % 2 == 0 for x in R) and any(x % 2 == 1 for x in R), (L, blocks)
    forced = reach(L, {(0, t, 1) for t in range(L)}); assert forced == {0}
    print(f"L = {L}: {count} block patterns with fewer than L blocks, both parities always reachable; L blocks force endpoint 0")
