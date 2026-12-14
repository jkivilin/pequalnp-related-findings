"""Combined procedure on valid W sampled directly (block coordinates): does cl_4 reach V, and is the
centralizer of polar(W) the block scalars? Counts instances where both fail."""
import sys, random
from collections import Counter
import f2, recover
from xl_n import valid
from xlfast import Closure, gens_sets
from cent_check import polar_from_set

n = int(sys.argv[1]); trials = int(sys.argv[2]); dlo = int(sys.argv[3]); dhi = int(sys.argv[4]); seed = int(sys.argv[5])
rng = random.Random(seed)
G = gens_sets(n)
c3, c4 = Closure(n, 3), Closure(n, 4)
hist = Counter()
seen = set()
for _ in range(trials):
    key = tuple(sorted(f2.rank_basis([rng.getrandbits(3 * n) for _ in range(rng.randint(dlo, dhi))]).values()))
    if not key or key in seen or not valid(key, n):
        continue
    seen.add(key)
    W = []
    for v in key:
        s = set()
        for k in range(3 * n):
            if (v >> k) & 1:
                s ^= G[k]
        W.append(s)
    a3 = c3.run(W, 3 * n)[0] == 3 * n
    a4 = a3 or c4.run(W, 3 * n)[0] == 3 * n
    cz = len(recover.centralizer([polar_from_set(w, 3 * n) for w in W], 3 * n)) == n
    hist[(len(key), "cl3" if a3 else ("cl4" if a4 else "cl>4"), "cent" if cz else "nocent")] += 1
    if not a4 and not cz:
        print("BOTH FAIL:", [oct(v) for v in key], flush=True)
print(f"n={n}: valid distinct W: {len(seen) and sum(hist.values())}")
for k in sorted(hist):
    print("  ", k, hist[k])
