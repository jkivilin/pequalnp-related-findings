"""Recovery of (L, T') for S_A = {u : q(Au) = 0}, q_i = z_i + x_i y_i, from accepted points only.

Pipeline (all deterministic once the accepted points are given):
  1. quadrics vanishing on the points  -> space V (dimension 3n when the points are generic)
  2. polar matrices of V               -> space P of alternating matrices
  3. C = {X : X^T M = M X for all M in P}  (expected: block scalars, dimension n)
  4. atoms of C                        -> blocks W_1..W_n (dimension 3 each)
  5. per block: the three nonzero points p1,p2,p3 of S; basis (p1, p2, p1+p2+p3)
  6. L = inverse of the basis matrix; T'(x,y,z) = (x, y, z + x∘y)
Coordinates: bits 0..n-1 = x, n..2n-1 = y, 2n..3n-1 = z.
"""
import random
import sys
from itertools import combinations

import f2


def in_graph(v, n):
    mask = (1 << n) - 1
    x, y, z = v & mask, (v >> n) & mask, (v >> (2 * n)) & mask
    return z == (x & y)


def make_instance(n, rng):
    A = f2.rand_invertible(3 * n, rng)
    return A, (lambda u: in_graph(f2.matvec(A, u), n))


def monomial_vector(u, N, pairs):
    """Evaluation of 1, u_i, u_i u_j (i<j) at u, packed as int."""
    v = 1 | (u << 1)
    base = 1 + N
    for k, (i, j) in enumerate(pairs):
        if (u >> i) & (u >> j) & 1:
            v |= 1 << (base + k)
    return v


def eval_quadric(Q, u, N, pairs):
    return bin(Q & monomial_vector(u, N, pairs)).count("1") & 1


def polar_matrix(Q, N, pairs):
    base = 1 + N
    M = [0] * N
    for k, (i, j) in enumerate(pairs):
        if (Q >> (base + k)) & 1:
            M[i] |= 1 << j
            M[j] |= 1 << i
    return M


def centralizer(polars, N):
    """All X (N x N) with X^T M = M X for every M in polars. Unknown X[a][b] -> bit a*N+b."""
    eqs = []
    for M in polars:
        # (X^T M)[i][k] = sum_a X[a][i] M[a][k];  (M X)[i][k] = sum_a M[i][a] X[a][k]
        for i in range(N):
            for k in range(N):
                e = 0
                for a in range(N):
                    if (M[a] >> k) & 1:
                        e ^= 1 << (a * N + i)
                    if (M[i] >> a) & 1:
                        e ^= 1 << (a * N + k)
                if e:
                    eqs.append(e)
    sols = f2.nullspace(eqs, N * N)
    mats = []
    for s in sols:
        mats.append([(s >> (a * N)) & ((1 << N) - 1) for a in range(N)])
    return mats


def atoms(Xs, N):
    """Split F^N by the commuting idempotents Xs: part -> X(part), (I+X)(part)."""
    parts = [[1 << i for i in range(N)]]
    for X in Xs:
        XT = X  # rows: (Xv)_a = <X[a], v>
        new = []
        for P in parts:
            im = f2.span_basis([f2.matvec(XT, v) for v in P])
            co = f2.span_basis([f2.matvec(XT, v) ^ v for v in P])
            for part in (im, co):
                if part:
                    new.append(part)
        parts = new
    return parts


def span_points(basis):
    pts = [0]
    for b in basis:
        pts += [p ^ b for p in pts]
    return pts[1:] if False else [p for p in pts if p]


def recover_from_points(points, n, verbose=False):
    N = 3 * n
    pairs = list(combinations(range(N), 2))
    nmono = 1 + N + len(pairs)
    rows = [monomial_vector(u, N, pairs) for u in points]
    V = f2.nullspace(rows, nmono)
    if len(V) != N:
        raise ValueError(f"vanishing quadric space has dimension {len(V)} != {N}; need more points")
    polars = [polar_matrix(Q, N, pairs) for Q in V]
    C = centralizer(polars, N)
    if len(C) != n:
        raise ValueError(f"centralizer dimension {len(C)} != {n}")
    blocks = atoms(C, N)
    if len(blocks) != n or any(len(b) != 3 for b in blocks):
        raise ValueError(f"block structure {[len(b) for b in blocks]}")
    ex, ey, ez = [], [], []
    for B in blocks:
        pts = [p for p in span_points(B) if all(eval_quadric(Q, p, N, pairs) == 0 for Q in V)]
        if len(pts) != 3:
            raise ValueError(f"block has {len(pts)} nonzero zero-points")
        p1, p2, p3 = sorted(pts)
        ex.append(p1)
        ey.append(p2)
        ez.append(p1 ^ p2 ^ p3)
    cols = ex + ey + ez  # column j = image of unit vector j under L^{-1}
    Linv = f2.transpose(cols, N)
    L = f2.inverse(Linv)
    if L is None:
        raise ValueError("L not invertible")
    return L


def accepts_LT(L, u, n):
    """last n coordinates of T'(L u) are zero, T'(x,y,z) = (x,y,z+x∘y)."""
    return in_graph(f2.matvec(L, u), n)


def sample_accepted_by_rejection(oracle, N, rng, counter):
    while True:
        u = rng.getrandbits(N)
        counter[0] += 1
        if oracle(u):
            return u


def recover_blackbox(oracle, n, rng, direct_sampler=None):
    """Draw accepted points until the vanishing quadrics have dimension 3n. Returns (L, #accepted, #queries)."""
    N = 3 * n
    pairs = list(combinations(range(N), 2))
    nmono = 1 + N + len(pairs)
    counter = [0]
    piv = {}
    pts = []
    while nmono - len(piv) > N:
        u = direct_sampler() if direct_sampler else sample_accepted_by_rejection(oracle, N, rng, counter)
        pts.append(u)
        r = f2.reduce(monomial_vector(u, N, pairs), piv)
        if r:
            p = r & -r
            for k in list(piv):
                if piv[k] & p:
                    piv[k] ^= r
            piv[p] = r
    return recover_from_points(pts, n), len(pts), counter[0]


def verify(L, oracle, n, rng, exhaustive_limit=18, trials=4000, accepted=()):
    N = 3 * n
    if N <= exhaustive_limit:
        return all(oracle(u) == accepts_LT(L, u, n) for u in range(1 << N))
    ok = all(oracle(u) == accepts_LT(L, u, n) for u in (rng.getrandbits(N) for _ in range(trials)))
    ok &= all(accepts_LT(L, u, n) for u in accepted)
    # points generated from the recovered description must be accepted by the oracle
    Linv = f2.inverse(L)
    mask = (1 << n) - 1
    for _ in range(trials):
        x, y = rng.getrandbits(n), rng.getrandbits(n)
        u = f2.matvec(Linv, x | (y << n) | ((x & y) << (2 * n)))
        ok &= oracle(u)
    return ok


if __name__ == "__main__":
    rng = random.Random(277)
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for n in range(1, nmax + 1):
        for t in range(5):
            A, oracle = make_instance(n, rng)
            Ainv = f2.inverse(A)
            mask = (1 << n) - 1

            def direct():
                x, y = rng.getrandbits(n), rng.getrandbits(n)
                return f2.matvec(Ainv, x | (y << n) | ((x & y) << (2 * n)))

            use_rej = n <= 5
            L, npts, nq = recover_blackbox(oracle, n, rng, None if use_rej else direct)
            ok = verify(L, oracle, n, rng)
            M = 1 + 3 * n + 3 * n * (3 * n - 1) // 2
            print(f"n={n} trial={t} accepted_points={npts} (monomials-3n={M - 3 * n}) "
                  f"queries={nq if use_rej else 'direct'} 2^n={1 << n} verify={'OK' if ok else 'FAIL'}",
                  flush=True)
            assert ok
