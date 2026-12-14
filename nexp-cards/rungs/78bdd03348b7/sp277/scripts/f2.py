"""F_2 linear algebra on Python ints (bit i = coordinate i)."""
import random


def rank_basis(rows):
    """Reduced echelon basis: dict pivot_bit -> row with that lowest set bit, pivot-reduced."""
    piv = {}
    for r in rows:
        r = reduce(r, piv)
        if r:
            p = r & -r
            for k in list(piv):
                if piv[k] & p:
                    piv[k] ^= r
            piv[p] = r
    return piv


def reduce(r, piv):
    while True:
        changed = False
        for p, b in piv.items():
            if r & p:
                r ^= b
                changed = True
        if not changed:
            return r


def nullspace(rows, ncols):
    """Basis of {v : <row, v> = 0 for all rows}; rows, v are ints over ncols bits."""
    piv = rank_basis(rows)
    pivbits = set(piv)
    free = [1 << j for j in range(ncols) if (1 << j) not in pivbits]
    out = []
    for f in free:
        v = f
        for p, b in piv.items():
            if b & f:
                v |= p
        out.append(v)
    return out


def matvec(M, v):
    """M: list of row ints; returns M v as int."""
    out = 0
    for i, r in enumerate(M):
        if bin(r & v).count("1") & 1:
            out |= 1 << i
    return out


def transpose(M, ncols):
    return [sum(((M[i] >> j) & 1) << i for i in range(len(M))) for j in range(ncols)]


def matmul(A, B, ncolsB):
    """(A B): rows of A combine rows of B."""
    out = []
    for r in A:
        acc = 0
        i = 0
        while r:
            if r & 1:
                acc ^= B[i]
            r >>= 1
            i += 1
        out.append(acc)
    return out


def inverse(M):
    n = len(M)
    aug = [M[i] | (1 << (n + i)) for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if (aug[r] >> c) & 1), None)
        if p is None:
            return None
        aug[c], aug[p] = aug[p], aug[c]
        for r in range(n):
            if r != c and (aug[r] >> c) & 1:
                aug[r] ^= aug[c]
    return [a >> n for a in aug]


def rand_invertible(n, rng=random):
    while True:
        M = [rng.getrandbits(n) for _ in range(n)]
        if inverse(M) is not None:
            return M


def span_basis(vecs):
    return list(rank_basis(vecs).values())
