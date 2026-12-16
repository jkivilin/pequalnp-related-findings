#!/usr/bin/env python3
"""Check elim.maxflow against an independent max bipartite matching on unit copies (Kuhn)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elim import maxflow  # noqa


def kuhn(left, right, adj):
    match = {}

    def try_(u, seen):
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in match or try_(match[v], seen):
                match[v] = u
                return True
        return False
    return sum(1 for u in left if try_(u, set()))


rng = random.Random(9)
for trial in range(400):
    nt = rng.randint(1, 7)
    types = list(range(nt))
    cap = {t: rng.randint(0, 4) for t in types}
    compat = set()
    for a in types:
        for b in types:
            if rng.random() < 0.35:
                compat.add((a, b))
    f = maxflow(types, types, cap, cap, compat)
    left = [(t, c) for t in types for c in range(cap[t])]
    right = [(t, c) for t in types for c in range(cap[t])]
    adj = {u: [v for v in right if (u[0], v[0]) in compat] for u in left}
    m = kuhn(left, right, adj)
    assert f == m, (trial, f, m)
print("maxflow == unit-copy matching on 400 random instances: OK")
