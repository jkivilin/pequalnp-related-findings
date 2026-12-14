"""List the n=3 quadric spaces W (zero set G) on which closure + centralizer does not give the blocks.
Coordinates of W: per block (a,b,c) = a*(z+xy) + b*(xz+z) + c*(yz+z); bits 3i..3i+2."""
import random, sys, functools
import f2, closure as cl, recover
from quadgates import polar_of

n = 3
N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
mask = (1 << n) - 1
Gset = {u for u in range(1 << N) if ((u >> (2 * n)) & mask) == ((u & mask) & ((u >> n) & mask))}
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
seen = set()
# gens order in closure.setup: block i -> gens[3i..3i+2] = (q, xz+z, yz+z)
def poly(v):
    return functools.reduce(lambda a, b: a ^ b, [gens[k] for k in range(9) if (v >> k) & 1], 0)
found = 0
for _ in range(int(sys.argv[1])):
    c = tuple(rng.getrandbits(9) for _ in range(rng.randint(3, 7)))
    key = tuple(sorted(f2.rank_basis(list(c)).values()))
    if key in seen or not key:
        continue
    seen.add(key)
    W = f2.span_basis([poly(v) for v in key])
    if not cl.zero_set_is_G(W, n, evalp, Gset, N):
        continue
    W2 = cl.closure(W, pmul, deg_le2, affine, nm, 9)
    C = recover.centralizer([polar_of(p, N) for p in W2], N)
    if len(C) != n:
        found += 1
        # weight enumerator: block supports of all elements
        elems = [0]
        for b in key:
            elems += [e ^ b for e in elems]
        sup = sorted(tuple(int((e >> (3 * i)) & 7) for i in range(3)) for e in elems if e)
        wts = sorted(sum(1 for t in s if t) for s in sup)
        print("dimW", len(key), "closure dim", len(W2), "cdim", len(C), "block-weights", wts)
        print("   basis (a,b,c per block as octal digits, block0 lowest):", [oct(v) for v in key])
print("hard cases:", found, "of", len(seen), "subspaces sampled")
