"""Exact Smith invariants of an integer moment matrix.
Method: (1) rank and pivot columns/rows modulo P = 2^31-1; (2) exact determinants (Bareiss) of a few r x r
submatrices on pivot rows and columns; every prime that divides an invariant factor divides all of them, so the primes
of their gcd are the only candidates; (3) for each candidate prime p, elimination over Z/p^e with pivots of least
p-adic valuation gives the exact p-parts of all invariant factors."""
import itertools, math, sys, random
import numpy as np
P = 2 ** 31 - 1

def rank_pivots(M, p=P):
    M = np.array(M, dtype=np.int64) % p
    rows, cols = M.shape; rk = 0; pc = []; perm = list(range(rows))
    for c in range(cols):
        if rk == rows: break
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0: continue
        q = rk + nz[0]
        if q != rk: M[[rk, q]] = M[[q, rk]]; perm[rk], perm[q] = perm[q], perm[rk]
        inv = pow(int(M[rk, c]), p - 2, p)
        M[rk] = (M[rk] * inv) % p
        below = np.nonzero(M[rk + 1:, c])[0] + rk + 1
        if len(below): M[below] = (M[below] - np.outer(M[below, c], M[rk])) % p
        pc.append(c); rk += 1
    return rk, pc, perm[:rk]

def bareiss_det(m):
    a = [list(map(int, r)) for r in m]; n = len(a); sign = 1; prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            q = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if q is None: return 0
            a[k], a[q] = a[q], a[k]; sign = -sign
        akk = a[k][k]; rowk = a[k]
        for i in range(k + 1, n):
            aik = a[i][k]; rowi = a[i]
            a[i] = [0] * (k + 1) + [(rowi[j] * akk - aik * rowk[j]) // prev for j in range(k + 1, n)]
        prev = akk
    return sign * a[n - 1][n - 1]

def val_elim(M, p, e):
    """valuations of the invariant factors at p (list, one per rank), by elimination over Z/p^e"""
    q = p ** e
    M = np.array(M, dtype=object) % q if q >= 2 ** 31 else np.array(M, dtype=np.int64) % q
    rows, cols = M.shape; vals = []; active_r = np.ones(rows, bool); active_c = np.ones(cols, bool)
    def valuation(x):
        v = 0
        while x % p == 0: x //= p; v += 1
        return v
    while True:
        sub = M[np.ix_(active_r, active_c)]
        if not sub.size: break
        best = None
        for v in range(e):
            mask = (sub % (p ** (v + 1))) != 0
            if mask.any():
                i, j = np.argwhere(mask)[0]; best = (v, i, j); break
        if best is None: break
        v, i, j = best
        ri = np.nonzero(active_r)[0][i]; cj = np.nonzero(active_c)[0][j]
        piv = int(M[ri, cj]); u = piv // (p ** v)
        uinv = pow(u, -1, q)
        col = M[:, cj].copy()
        fac = ((col // (p ** v)) * uinv) % q
        fac[ri] = 0; fac[~active_r] = 0
        nzr = np.nonzero(fac)[0]
        if len(nzr): M[nzr] = (M[nzr] - np.outer(fac[nzr], M[ri])) % q
        active_r[ri] = False; active_c[cj] = False; vals.append(v)
    return vals

def smith_invariants(M, name='', minors=3, trial=10 ** 6):
    M = np.array(M, dtype=np.int64); M = M[np.abs(M).sum(axis=1) > 0]
    r, pc, pr = rank_pivots(M)
    g = 0
    rng = random.Random(1)
    for trial_i in range(minors):
        if trial_i == 0: cols, rws = pc, pr
        else:
            order = list(range(M.shape[1])); rng.shuffle(order)
            r2, pc2, pr2 = rank_pivots(M[:, order]); cols = [order[c] for c in pc2]; rws = pr2
        d = bareiss_det(M[np.ix_(rws, cols)].tolist())
        g = math.gcd(g, abs(d))
        if g == 1: break
    primes = []; rest = g; pp = 2
    while pp <= trial and rest > 1:
        if rest % pp == 0:
            primes.append(pp)
            while rest % pp == 0: rest //= pp
        pp += 1
    inv = [1] * r; note = ''
    if rest > 1: note = f' (unfactored cofactor of the minor gcd: {rest}; primes above {trial} not examined)'
    for p in primes:
        e = max(2, int(math.log(2 ** 30, p)))
        vals = sorted(val_elim(M, p, e))
        assert len(vals) == r, (p, len(vals), r)
        for i, v in enumerate(vals): inv[i] *= p ** v
    inv.sort()
    nontriv = [d for d in inv if d != 1]
    from collections import Counter
    print(f'{name}: {M.shape[0]} nonzero rows x {M.shape[1]} columns, rank {r}; gcd of {minors} maximal minors has primes {primes}{note}; '
          f'invariant factors: {r - len(nontriv)} ones, others {dict(sorted(Counter(nontriv).items()))}; largest {inv[-1] if inv else None}', flush=True)
    return inv

def moment_rows(points, k, t, rows=None):
    if rows is None: rows = [S for d in range(t + 1) for S in itertools.combinations(range(k), d)]
    return [[1 if all(x[c] for c in S) else 0 for x in points] for S in rows]

if __name__ == '__main__':
    what = sys.argv[1]
    if what == 'slice':            # Hamming slice |x| = w in {0,1}^k
        k, w, t = (int(v) for v in sys.argv[2:5])
        pts = [x for x in itertools.product((0, 1), repeat=k) if sum(x) == w]
        inv = smith_invariants(moment_rows(pts, k, t), f'slice k={k} w={w} t={t}')
        pred = sorted(math.comb(w - i, t - i) for i in range(t + 1) for _ in range(math.comb(k, i) - (math.comb(k, i - 1) if i else 0)))
        print('   Wilson diagonal form of the t-vs-w inclusion matrix alone:', 'equal' if pred == inv else f'different from the invariants of all rows <= t')
    elif what == 'cube':
        k, t = int(sys.argv[2]), int(sys.argv[3])
        pts = list(itertools.product((0, 1), repeat=k))
        smith_invariants(moment_rows(pts, k, t), f'full cube k={k} t={t}')
    elif what == 'pattern':        # our slice family domain: at most j ones among the first r coordinates
        k, r, t = (int(v) for v in sys.argv[2:5]); j = t - 1
        pts = [x for x in itertools.product((0, 1), repeat=k) if sum(x[:r]) <= j]
        smith_invariants(moment_rows(pts, k, t), f'pattern-weight domain k={k} r={r} t={t}')
    elif what == 'obstruction':
        l, c, B, t = (int(v) for v in sys.argv[2:6]); k = 1 + l + c * B
        F = [0, 1, 1, 1]
        for i in range(4, l + 1): F.append(F[i - 1] + F[i - 3])
        e = lambda i: tuple(1 if q == i else 0 for q in range(1, l + 1))
        add = lambda *vs: tuple(sum(x) for x in zip(*vs))
        G = [tuple([0] * l), e(l), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, l + 1)]
        frees = list(itertools.product((0, 1), repeat=c * B))
        ok = lambda y: all(sum(y[c * b:c * b + c]) < c for b in range(B))
        full = [(1,) + z + y for z in itertools.product((0, 1), repeat=l) for y in frees]
        good = [(0,) + z + y for z in G for y in frees]
        thin = [(0,) + e(1) + y for y in frees if ok(y)]
        print(f'obstruction analog l={l} c={c} B={B} t={t} k={k} F_l={F[l]}')
        smith_invariants(moment_rows(full + good + thin, k, t), '  whole domain (with the a=1 half-cube)')
        rows0 = [S for d in range(t + 1) for S in itertools.combinations(range(1, k), d)]
        smith_invariants(moment_rows(good + thin, k, t, rows0), '  sector a=0 alone (good types and thin type)')
        smith_invariants(moment_rows(good, k, t, rows0), '  sector a=0, good types only')
