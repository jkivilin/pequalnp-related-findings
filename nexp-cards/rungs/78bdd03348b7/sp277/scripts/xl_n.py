"""Least closure degree D for sampled valid quadric spaces W (zero set exactly G) at given n.
W is sampled in block coordinates (a,b,c) per block; validity = no nonzero 'transversal' zero
(at most one non-G point per block), tested combinatorially."""
import sys, functools, random, itertools
from collections import Counter
import f2, closure as cl
from xl import closure_D

VALS = lambda t: (((t & 1) ^ ((t >> 1) & 1) ^ ((t >> 2) & 1)), ((t & 1) ^ ((t >> 1) & 1)),
                  ((t & 1) ^ ((t >> 2) & 1)), (t & 1))  # values at the 4 non-G points of a block


def valid(key, n):
    # each basis element -> per block 4 values; transversal: choose per block None or a point 0..3
    tabs = [[VALS((v >> (3 * i)) & 7) for i in range(n)] for v in key]
    for choice in itertools.product(range(5), repeat=n):
        if not any(c < 4 for c in choice):
            continue
        if all(sum(t[i][c] for i, c in enumerate(choice) if c < 4) % 2 == 0 for t in tabs):
            return False
    return True


if __name__ == "__main__":
    n = int(sys.argv[1]); trials = int(sys.argv[2]); Dmax = int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
    rng = random.Random(seed)
    hist = Counter()
    worst = None
    for _ in range(trials):
        d = rng.randint(n, (int(sys.argv[5]) if len(sys.argv) > 5 else 3 * n - 1))
        key = tuple(sorted(f2.rank_basis([rng.getrandbits(3 * n) for _ in range(d)]).values()))
        if not key or not valid(key, n):
            continue
        W = [functools.reduce(lambda a, b: a ^ b, [gens[k] for k in range(3 * n) if (v >> k) & 1], 0) for v in key]
        need = None
        for D in range(3, Dmax + 1):
            if len(closure_D(W, D, n, nm, 3 * n)) == 3 * n:
                need = D
                break
        hist[(len(key), need)] += 1
        if need is None or (worst is None or (need or 99) > worst[0]):
            worst = (need or 99, [oct(v) for v in key])
            print("new worst:", need, "dimW", len(key), worst[1], flush=True)
    print("histogram (dimW, least D or None):")
    for k in sorted(hist, key=lambda t: (t[0], t[1] or 99)):
        print(" ", k, hist[k])
