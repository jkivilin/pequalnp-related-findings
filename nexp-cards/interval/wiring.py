#!/usr/bin/env python3
"""Project 268, card 0b29669455f2 (self-contained): check the explicit wiring for n = 1..60.
3n sources, 9n binary gates in topological order; gate 1 reads sources 1 and 2; gate t >= 2 reads gate t-1 and one
more vertex: for t = 2..6n-1 the remaining source uses in order (sources 1 and 2 once more, the others twice), for
t = 6n..9n the gate t-2.  Checks: inputs distinct and earlier; every vertex except the last has fanout 1 or 2; every
vertex reaches the last gate; total charge (fanout - 1, floored at 0) is 6n + 1; hence removing the charges of any 2n
vertices leaves at least 4n + 1."""
for n in range(1, 61):
    S, Gn = 3 * n, 9 * n; N = S + Gn                      # vertices 0..S-1 sources, S..N-1 gates
    extra = [0, 1] + [v for v in range(2, S) for _ in (0, 1)]; assert len(extra) == 6 * n - 2
    ins = {}
    for t in range(1, Gn + 1):
        g = S + t - 1
        if t == 1: ins[g] = (0, 1)
        elif t <= 6 * n - 1: ins[g] = (g - 1, extra[t - 2])
        else: ins[g] = (g - 1, g - 2)
    fan = [0] * N
    for g, (a, b) in ins.items():
        assert a != b and a < g and b < g; fan[a] += 1; fan[b] += 1
    assert fan[N - 1] == 0 and all(1 <= f <= 2 for f in fan[:-1])
    reach = [False] * N; reach[N - 1] = True
    for g in range(N - 1, S - 1, -1):
        if reach[g]:
            for a in ins[g]: reach[a] = True
    assert all(reach)
    charge = [max(0, f - 1) for f in fan]; total = sum(charge); assert total == 6 * n + 1 and max(charge) <= 1
    assert total - 2 * n >= 4 * n + 1
print("wiring checked for n = 1..60: legal, total charge 6n + 1, every charge at most 1, so any 2n deletions leave at least 4n + 1")
