"""Question: let W be a space of quadrics (deg <= 2 polynomial functions on F_2^{3n}) contained in
V = I_2(G) (quadrics vanishing on G = prod of graphs z=xy) with common zero set exactly G.
Does the iterated closure  W <- span{ l*g : l affine, g in W } ∩ {deg <= 2}  reach V?
Brute force: n=2 exhaustive over all subspaces of V (dim 6); n=3 sampled.
Polynomials are stored as multilinear monomial sets -> int bitmask over all monomials (subsets of vars).
"""
import itertools
import random
import sys

import f2


def setup(n):
    N = 3 * n
    nm = 1 << N  # monomial = subset mask of variables; polynomial = int with bit per monomial

    def pmul(p, q):
        r = 0
        ms_p = [m for m in range(nm) if (p >> m) & 1]
        ms_q = [m for m in range(nm) if (q >> m) & 1]
        for a in ms_p:
            for b in ms_q:
                r ^= 1 << (a | b)
        return r

    def var(i):
        return 1 << (1 << i)

    one = 1 << 0
    gens = []
    for i in range(n):
        x, y, z = var(i), var(n + i), var(2 * n + i)
        gens += [z ^ pmul(x, y), pmul(x, z) ^ z, pmul(y, z) ^ z]
    deg_le2 = sum(1 << m for m in range(nm) if bin(m).count("1") <= 2)
    affine = [one] + [var(i) for i in range(N)]

    def evalp(p, u):
        # sum over monomials m subset of u
        s = 0
        m = u
        while True:
            s ^= (p >> m) & 1
            if m == 0:
                break
            m = (m - 1) & u
        return s

    return N, nm, pmul, gens, deg_le2, affine, evalp


def closure(W, pmul, deg_le2, affine, nm, target_dim):
    W = f2.span_basis(W)
    while True:
        prods = [pmul(l, g) for l in affine for g in W]
        # intersect span(prods) with deg<=2: eliminate high-degree monomials first
        hi = ((1 << nm) - 1) ^ deg_le2
        # echelonize w.r.t. high bits: move high part to low bit positions for pivoting
        rows = []
        for p in prods:
            rows.append(((p & hi)) | ((p & deg_le2) << nm))  # high part in low bits => pivots there first
        piv = f2.rank_basis(rows)
        newW = [r >> nm for r in piv.values() if (r & ((1 << nm) - 1)) == 0]
        newW = f2.span_basis(newW)
        if len(newW) == len(W):
            return W
        W = newW
        if len(W) >= target_dim:
            return W


def zero_set_is_G(W, n, evalp, Gset, N):
    for u in range(1 << N):
        if u in Gset:
            continue
        if all(evalp(g, u) == 0 for g in W):
            return False
    return True


def subspaces(dim):
    """All subspaces of F_2^dim as reduced-echelon bases (tuples of ints)."""
    seen = set()
    out = []
    def rec(basis_set):
        key = tuple(sorted(f2.rank_basis(basis_set).values()))
        if key in seen:
            return
        seen.add(key)
        out.append(key)
        span = {0}
        for b in key:
            span |= {s ^ b for s in span}
        for v in range(1, 1 << dim):
            if v not in span:
                rec(list(key) + [v])
    rec([])
    return out


if __name__ == "__main__":
    n = int(sys.argv[1])
    N, nm, pmul, gens, deg_le2, affine, evalp = setup(n)
    mask = (1 << n) - 1
    Gset = {u for u in range(1 << N) if ((u >> (2 * n)) & mask) == ((u & mask) & ((u >> n) & mask))}
    rng = random.Random(1)
    total = good = bad = 0
    nontri = 0
    if n <= 2:
        cands = subspaces(3 * n)
    else:
        cands = []
        for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
            d = rng.randint(n, 3 * n)
            cands.append(tuple(rng.getrandbits(3 * n) for _ in range(d)))
    for c in cands:
        W = []
        for v in c:
            p = 0
            for k in range(3 * n):
                if (v >> k) & 1:
                    p ^= gens[k]
            W.append(p)
        W = f2.span_basis(W)
        if not W or not zero_set_is_G(W, n, evalp, Gset, N):
            continue
        total += 1
        cl = closure(W, pmul, deg_le2, affine, nm, 3 * n)
        if len(cl) == 3 * n:
            good += 1
        else:
            bad += 1
            print("FAIL closure dim", len(cl), "W dim", len(W), c)
    print(f"n={n}: subspaces with zero set G: {total}; closure reaches V: {good}; fails: {bad}")
