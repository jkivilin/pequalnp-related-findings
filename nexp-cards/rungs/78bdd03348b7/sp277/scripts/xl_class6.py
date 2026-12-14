import sys, functools, time
import f2, closure as cl
from xl_class import closure_mons
from xl_check6 import W_from_U
import tsys
n, U = 6, [[0, 6, 1, 5, 7, 5], [1, 6, 6, 7, 1, 1], [0, 3, 1, 6, 7, 1], [0, 5, 7, 5, 0, 5], [6, 1, 2, 1, 7, 0]]
N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
key = W_from_U(U, n)
W = [functools.reduce(lambda a, b: a ^ b, [gens[k] for k in range(3 * n) if (v >> k) & 1], 0) for v in key]
blk = lambda i: i % n
low = [0] + [1 << i for i in range(N)]
single = [(1 << i) | (1 << j) for i in range(N) for j in range(i + 1, N) if blk(i) == blk(j)]
cross = [(1 << i) | (1 << j) for i in range(N) for j in range(i + 1, N) if blk(i) != blk(j)]
triple = [(1 << i) | (1 << (n + i)) | (1 << (2 * n + i)) for i in range(n)]
for name, mons in (("single", low + single), ("single+triple", low + single + triple), ("cross", low + cross)):
    t0 = time.time()
    print(name, closure_mons(W, mons, nm, 3 * n), f"{time.time() - t0:.0f}s", flush=True)
