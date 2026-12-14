"""Which degree-2 multipliers are needed? Classes: 'single' = monomials inside one block (deg<=2),
'cross' = products of two variables from different blocks, plus all deg<=1 monomials in both."""
import sys, functools
import f2, closure as cl
from xl_u import annihilator, u_valid


def closure_mons(W, mons, nm, target):
    deg_le2 = sum(1 << m for m in range(nm) if bin(m).count("1") <= 2)
    hi = ((1 << nm) - 1) ^ deg_le2

    def mmul(m, p):
        r = 0
        q = p
        while q:
            low = q & -q
            r ^= 1 << (m | (low.bit_length() - 1))
            q ^= low
        return r

    W = f2.span_basis(W)
    rounds = 0
    while True:
        rounds += 1
        prods = [mmul(m, g) for m in mons for g in W]
        rows = [(p & hi) | ((p & deg_le2) << nm) for p in prods]
        piv = f2.rank_basis(rows)
        newW = f2.span_basis([r >> nm for r in piv.values() if (r & ((1 << nm) - 1)) == 0])
        if len(newW) == len(W) or len(newW) >= target:
            return len(newW), rounds
        W = newW


for n, Ugens in [(3, [[5, 7, 2], [2, 4, 6]]), (3, [[1, 2, 6], [5, 4, 1]])]:
    N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
    assert u_valid(Ugens, n)
    key = annihilator(Ugens, n)
    W = [functools.reduce(lambda a, b: a ^ b, [gens[k] for k in range(3 * n) if (v >> k) & 1], 0) for v in key]
    blk = lambda i: i % n  # variable i belongs to block i mod n (x_i, y_i, z_i at i, n+i, 2n+i)
    low = [0] + [1 << i for i in range(N)]
    single = [(1 << i) | (1 << j) for i in range(N) for j in range(i + 1, N) if blk(i) == blk(j)]
    cross = [(1 << i) | (1 << j) for i in range(N) for j in range(i + 1, N) if blk(i) != blk(j)]
    print("n", n, "U", Ugens, "dimW", len(key))
    print("  deg<=1 only:", closure_mons(W, low, nm, 3 * n))
    print("  + single-block quadratic monomials:", closure_mons(W, low + single, nm, 3 * n))
    print("  + cross-block quadratic monomials:", closure_mons(W, low + cross, nm, 3 * n))
    print("  single-block only, all functions of one block (deg<=3):",
          closure_mons(W, low + single + [(1 << i) | (1 << (n + i)) | (1 << (2 * n + i)) for i in range(n)], nm, 3 * n))
