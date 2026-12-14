"""AND-of-arbitrary-quadric-gates case: W = any space of quadrics inside V = I_2(G) with zero set G.
For each such W test (hidden coordinates, A = I; all steps are GL-equivariant):
  (a) closure: degree-3 affine-multiplier closure reaches V
  (b) centralizer of polar(W) is exactly the block scalars (dimension n) -> blocks recoverable
  (c) closure, then centralizer
n=2 exhaustive, n=3 sampled.
"""
import random
import sys
from collections import Counter

import f2
import closure as cl
import recover


def polar_of(p, N):
    M = [0] * N
    for i in range(N):
        for j in range(i + 1, N):
            if (p >> ((1 << i) | (1 << j))) & 1:
                M[i] |= 1 << j
                M[j] |= 1 << i
    return M


if __name__ == "__main__":
    n = int(sys.argv[1])
    N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
    mask = (1 << n) - 1
    Gset = {u for u in range(1 << N) if ((u >> (2 * n)) & mask) == ((u & mask) & ((u >> n) & mask))}
    rng = random.Random(5)
    if n <= 2:
        cands = cl.subspaces(3 * n)
    else:
        cands = [tuple(rng.getrandbits(3 * n) for _ in range(rng.randint(n, 3 * n)))
                 for _ in range(int(sys.argv[2]))]
    stats = Counter()
    seen = set()
    for c in cands:
        key = tuple(sorted(f2.rank_basis(list(c)).values()))
        if key in seen:
            continue
        seen.add(key)
        W = f2.span_basis([sum_g for sum_g in (
            __import__("functools").reduce(lambda a, b: a ^ b, [gens[k] for k in range(3 * n) if (v >> k) & 1], 0)
            for v in key) if sum_g])
        if not W or not cl.zero_set_is_G(W, n, evalp, Gset, N):
            continue
        stats["valid"] += 1
        W2 = cl.closure(W, pmul, deg_le2, affine, nm, 3 * n)
        a = len(W2) == 3 * n
        cdim = len(recover.centralizer([polar_of(p, N) for p in W], N))
        cdim2 = len(recover.centralizer([polar_of(p, N) for p in W2], N))
        stats[f"closure_full={a}"] += 1
        stats[f"centralizer_dim_n(direct)={cdim == n}"] += 1
        stats[f"centralizer_dim_n(after closure)={cdim2 == n}"] += 1
        if cdim2 != n:
            stats[f"hard: dimW={len(W)} dimClosure={len(W2)} cdim={cdim2}"] += 1
    for k in sorted(stats):
        print(k, stats[k])
