"""Instance lists for glue.py. Fixed seed. Output lines: N A TAG AHEX BHEX.
Families (B = upper shadow of A unless the tag ends in m, where about half of the remaining
weight-(a+1) points are added at random):
  g5   : all graphs on 5 vertices up to isomorphism (a = 2), tags g5_<k>s and g5_<k>m
  g6   : 60 random graphs on 6 vertices (a = 2), edge probability 0.2 .. 0.8
  h6   : 40 random 3-uniform families on 6 points (a = 3), 2 .. 8 triples
  g7   : 30 random graphs on 7 vertices (a = 2)
  h7   : 20 random 3-uniform families on 7 points (a = 3), 2 .. 8 triples
"""
import random, sys
from itertools import permutations, combinations

def slice_points(n, w):
    return [t for t in range(1 << n) if bin(t).count("1") == w]

def shadow(n, a, AS):
    return [q for q in slice_points(n, a + 1) if any(p & q == p for p in AS)]

def hexof(points, sl):
    idx = {p: r for r, p in enumerate(sl)}
    return format(sum(1 << idx[p] for p in points), "x")

def line(n, a, tag, AS, extra_rng=None):
    sa, sb = slice_points(n, a), slice_points(n, a + 1)
    BS = shadow(n, a, AS)
    if extra_rng is not None:
        BS = BS + [q for q in sb if q not in BS and extra_rng.random() < 0.5]
    return f"{n} {a} {tag} {hexof(AS, sa)} {hexof(BS, sb)}"

def main():
    which = sys.argv[1]
    rng = random.Random(371)
    out = []
    if which == "g5":
        n = 5; sa = slice_points(n, 2); seen = set(); k = 0
        perms = list(permutations(range(n)))
        def canon(AS):
            best = None
            for pm in perms:
                img = tuple(sorted(sum(1 << pm[i] for i in range(n) if (p >> i) & 1) for p in AS))
                if best is None or img < best:
                    best = img
            return best
        for mask in range(1 << len(sa)):
            AS = [p for r, p in enumerate(sa) if (mask >> r) & 1]
            c = canon(AS)
            if c in seen:
                continue
            seen.add(c)
            out.append(line(n, 2, f"g5_{k:02d}s", list(c)))
            out.append(line(n, 2, f"g5_{k:02d}m", list(c), rng))
            k += 1
        assert k == 34, k            # number of graphs on 5 vertices up to isomorphism
    elif which in ("g6", "g7"):
        n = int(which[1]); sa = slice_points(n, 2); cnt = 60 if n == 6 else 30
        for k in range(cnt):
            pr = 0.2 + 0.6 * k / (cnt - 1)
            AS = [p for p in sa if rng.random() < pr]
            out.append(line(n, 2, f"{which}_{k:02d}s", AS))
    elif which in ("h6", "h7"):
        n = int(which[1]); sa = slice_points(n, 3); cnt = 40 if n == 6 else 20
        for k in range(cnt):
            AS = rng.sample(sa, 2 + k % 7)
            out.append(line(n, 3, f"{which}_{k:02d}s", AS))
    print("\n".join(out))

main()
