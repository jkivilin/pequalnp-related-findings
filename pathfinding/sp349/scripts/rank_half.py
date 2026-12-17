"""Finite test of the inner claim of Lemma 3.4 (Xiao, arXiv 2612.22450): if G_1..G_s commute and are
idempotent on a subspace Y of K^N and have zero common kernel in Y, then some 0/1 combination M = sum c_i G_i
has rank at least dim(Y)/2 on Y. The G_i need not preserve Y.
Test model over F_p: G_i = S D_i S^{-1} with D_i diagonal 0/1 (so they commute and are idempotent everywhere),
Y a random subspace; instances where the common kernel in Y is nonzero are skipped. For each instance the best
combination is found by brute force over all 2^s choices; a reverse greedy choice in the spirit of the proof
(at step j keep the option with the larger rank on Y_j) is also tried. Exact arithmetic mod p.
"""
import itertools, random, sys

def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p); rows[rk] = [(x * inv) % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def matmul(A, B, p):
    return [[sum(a * b for a, b in zip(r, c)) % p for c in zip(*B)] for r in A]

def inv_mod(A, p):
    n = len(A); M = [A[i][:] + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] % p), None)
        if piv is None: return None
        M[c], M[piv] = M[piv], M[c]
        iv = pow(M[c][c], p - 2, p); M[c] = [(x * iv) % p for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] % p:
                f = M[i][c]; M[i] = [(x - f * y) % p for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]

def main():
    rng = random.Random(349); tested = 0; worst = 2.0; greedy_fail = 0
    for trial in range(4000):
        p = rng.choice([2, 3, 5]); N = rng.randint(4, 9); s = rng.randint(1, 5); dY = rng.randint(1, N)
        S = [[rng.randrange(p) for _ in range(N)] for _ in range(N)]
        Si = inv_mod(S, p)
        if Si is None: continue
        G = []
        for _ in range(s):
            D = [[(rng.randrange(2) if i == j else 0) for j in range(N)] for i in range(N)]
            G.append(matmul(matmul(S, D, p), Si, p))
        Ycols = [[rng.randrange(p) for _ in range(N)] for _ in range(dY)]      # basis vectors (rows)
        if rank_mod(Ycols, p) < dY: continue
        img = lambda M: [[sum(M[i][k] * y[k] for k in range(N)) % p for i in range(N)] for y in Ycols]
        # common kernel in Y is zero iff the stacked map Y -> (K^N)^s is injective
        stacked = [sum((img(Gi)[j] for Gi in G), []) for j in range(dY)]
        if rank_mod(stacked, p) < dY: continue
        tested += 1
        def comb(c):
            M = [[sum(c[i] * G[i][a][b] for i in range(s)) % p for b in range(N)] for a in range(N)]
            return rank_mod(img(M), p)
        best = max(comb(c) for c in itertools.product([0, 1], repeat=s))
        assert 2 * best >= dY, ("claim fails", p, N, s, dY, best)
        worst = min(worst, best / dY)
        # greedy of the proof: reverse order, keep the choice with the larger rank on Y_j
        c = [0] * s
        def Yj(j):  # basis of Y_j = Y cap ker G_1 .. G_{j-1} (0-based: kernels of G[0..j-1])
            if j == 0: return Ycols
            st = [sum((img(G[i])[k] for i in range(j)), []) for k in range(dY)]
            # kernel of the map Y -> stacked: solve by row reduction on [st | I]
            M = [st[k][:] + [int(k == l) for l in range(dY)] for k in range(dY)]
            w = len(st[0]); rk = 0
            for col in range(w):
                piv = next((i for i in range(rk, dY) if M[i][col] % p), None)
                if piv is None: continue
                M[rk], M[piv] = M[piv], M[rk]
                iv = pow(M[rk][col], p - 2, p); M[rk] = [(x * iv) % p for x in M[rk]]
                for i in range(dY):
                    if i != rk and M[i][col] % p:
                        f = M[i][col]; M[i] = [(x - f * y) % p for x, y in zip(M[i], M[rk])]
                rk += 1
            ker = [M[i][w:] for i in range(rk, dY)]
            return [[sum(k[l] * Ycols[l][t] for l in range(dY)) % p for t in range(N)] for k in ker]
        for j in reversed(range(s)):
            Yb = Yj(j)
            if not Yb: continue
            def rk_on(cc):
                M = [[sum(cc[i] * G[i][a][b] for i in range(s)) % p for b in range(N)] for a in range(N)]
                return rank_mod([[sum(M[i][k] * y[k] for k in range(N)) % p for i in range(N)] for y in Yb], p)
            c0 = c[:]; c1 = c[:]; c1[j] = 1
            c = c1 if rk_on(c1) > rk_on(c0) else c0
        if 2 * comb(c) < dY: greedy_fail += 1
    print(f"instances tested: {tested}; claim holds in all; least best-rank/dim(Y) = {worst:.3f}; "
          f"greedy choice below half: {greedy_fail}")
main()
