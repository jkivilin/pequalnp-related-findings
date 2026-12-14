"""Degree-D closure (XL style): W <- span{ m*g : m monomial of degree <= D-2, g in W } ∩ {deg <= 2},
iterated to a fixed point. Reports the least D reaching the full V = I_2(G) for the n=3 hard cases."""
import sys, functools, random
import f2, closure as cl, recover
from quadgates import polar_of


def closure_D(W, D, n, nm, target):
    N = 3 * n
    mons = [m for m in range(nm) if bin(m).count("1") <= D - 2]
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
    while True:
        prods = [mmul(m, g) for m in mons for g in W]
        rows = [(p & hi) | ((p & deg_le2) << nm) for p in prods]
        piv = f2.rank_basis(rows)
        newW = f2.span_basis([r >> nm for r in piv.values() if (r & ((1 << nm) - 1)) == 0])
        if len(newW) == len(W) or len(newW) >= target:
            return newW
        W = newW


if __name__ == "__main__":
    n = 3
    N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
    cases = [[0o140, 0o410, 0o501, 0o604, 0o702], [0o601, 0o602, 0o620, 0o704, 0o710],
             [0o2, 0o20, 0o104, 0o201, 0o240, 0o310], [0o102, 0o140, 0o201, 0o224, 0o310]]
    for key in cases:
        W = [functools.reduce(lambda a, b: a ^ b, [gens[k] for k in range(9) if (v >> k) & 1], 0) for v in key]
        res = []
        for D in range(3, 8):
            res.append((D, len(closure_D(W, D, n, nm, 9))))
        print([oct(v) for v in key], "closure dims by D:", res)
