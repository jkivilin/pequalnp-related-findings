#!/usr/bin/env python3
"""309: the family of the TWO-LAYER-DUEL card draft: r_i(z) = z_i * z_c(i). Self-contained; python3 -I.
Checks |S| = 4^n and whether linear graph coordinates exist (exhaustive), for the cases quoted on the card."""
import itertools
def bit(z, i): return (z >> i) & 1
def accept_set(n, c):
    S = []
    for u in range(1 << (3 * n)):
        x = u & ((1 << n) - 1); y = (u >> n) & ((1 << n) - 1); z = u >> (2 * n)
        r = sum((bit(z, i) & bit(z, c[i])) << i for i in range(n) if c[i] is not None)
        if z == ((x ^ r) & y): S.append(u)
    return S
def search(n, S):
    D = set(a ^ b for a, b in itertools.combinations(S, 2))
    free = [v for v in range(1, 1 << (3 * n)) if v not in D]
    def extend(span, dim, start):
        if dim == n: return True
        for idx in range(start, len(free)):
            v = free[idx]
            if v in span: continue
            new = {s ^ v for s in span}
            if any(t in D for t in new): continue
            if extend(span | new, dim + 1, idx + 1): return True
        return False
    return extend({0}, 0, 0)
for name, n, c in (("n=2, c(1)=2, second gate plain", 2, [1, None]), ("n=2, c = (2,1)", 2, [1, 0]),
                   ("n=3, cyclic c = (2,3,1)", 3, [1, 2, 0]), ("n=3, c(1)=2, others plain", 3, [1, None, None])):
    S = accept_set(n, c)
    print("%-34s |S| = %3d (4^n = %3d)  linear graph coordinates: %s" % (name, len(S), 4 ** n, "yes" if search(n, S) else "NONE"))
