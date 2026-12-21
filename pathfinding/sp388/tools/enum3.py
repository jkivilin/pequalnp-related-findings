"""Second method: enumerate every circuit with at most 3 gates (unbounded fan-in AND/OR over the 8
literals, fan-out free) and record, per function and depth limit, the fewest gates.
A gate reads a set of literals and a set of earlier gates; the AND (OR) of a set of literals is one of
82 cubes (clauses), including the empty one and the contradictory one, so gates are enumerated by
(type, cube or clause, subset of earlier gates). Usage: enum3.py OUT.json
OUT: {"<table>": {"1": s, "2": s, "3": s}} = least size with depth <= 1, 2, 3 (only if <= 3 gates).
Self-contained, standard library only.
"""
import itertools
import json
import sys

FULL = 0xFFFF
LIT = []
for i in range(4):
    p = sum(1 << r for r in range(16) if r >> i & 1)
    LIT += [p, FULL ^ p]
CUBE, CLAUSE = set(), set()
for m in range(256):
    a, o = FULL, 0
    for j in range(8):
        if m >> j & 1:
            a &= LIT[j]
            o |= LIT[j]
    CUBE.add(a)
    CLAUSE.add(o)
CUBE, CLAUSE = sorted(CUBE), sorted(CLAUSE)
assert len(CUBE) == 82 and len(CLAUSE) == 82


def outs(prev):
    """All (value, depth) of one more gate reading literals and any subset of prev = [(value, depth)]."""
    res = set()
    for k in range(len(prev) + 1):
        for sub in itertools.combinations(prev, k):
            d = 1 + max((x[1] for x in sub), default=0)
            a, o = FULL, 0
            for v, _ in sub:
                a &= v
                o |= v
            for c in CUBE:
                res.add((a & c, d))
            for c in CLAUSE:
                res.add((o | c, d))
    return res


def main():
    best = {}
    def note(v, d, s):
        if 0 < v < FULL:
            for D in range(d, 4):
                key = (v, D)
                if best.get(key, 9) > s:
                    best[key] = s
    for t in LIT:
        note(t, 0, 0)
    g1s = outs([])
    for v1, d1 in g1s:
        note(v1, d1, 1)
    seen2 = set()
    for g1 in sorted(g1s):
        for g2 in outs([g1]):
            note(g2[0], g2[1], 2)
            key = (g1, g2)
            if key in seen2:
                continue
            seen2.add(key)
            for v3, d3 in outs([g1, g2]):
                note(v3, d3, 3)
    out = {}
    for (v, D), s in best.items():
        if D >= 1:
            out.setdefault(str(v), {})[str(D)] = s
    json.dump(out, open(sys.argv[1], "w"))
    for D in (1, 2, 3):
        hist = {}
        for (v, d), s in best.items():
            if d == D:
                hist[s] = hist.get(s, 0) + 1
        print("depth <=", D, "functions per size:", sorted(hist.items()))


if __name__ == "__main__":
    main()
