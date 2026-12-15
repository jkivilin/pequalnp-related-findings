#!/usr/bin/env python3
"""e59d local search: start from a cc43 6x6 pattern and change one cell at a
time, keeping every star structurally singular and the 25 positive support
conditions, to minimise the number of missing-edge sets Y (not inside a
star) with det N(1_Y) = 0 for fixed random constants.  Screening is modular
(two primes); a hit is written out and must be re-checked exactly with
e59d_check.py.

Usage: python3 e59d_local.py START.json SEED SECONDS"""
import itertools, json, random, sys, time
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck

P1, P2 = 2147483647, 1000000007
N = 6
PERMS = list(itertools.permutations(range(N)))
YS = [frozenset(k for k in range(10) if m >> k & 1) for m in range(1024)]
YS = [Y for Y in YS if not any(Y <= ck.STARS[v] for v in range(5))]
E_, K_ = 0, 1


def det_mod(A, p):
    A = [row[:] for row in A]
    d = 1
    for c in range(N):
        piv = next((r for r in range(c, N) if A[r][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d = d * A[c][c] % p
        inv = pow(A[c][c], p - 2, p)
        for r in range(c + 1, N):
            f = A[r][c] * inv % p
            if f:
                A[r] = [(a - f * b) % p for a, b in zip(A[r], A[c])]
    return d % p


def has_pm(ok):
    match = [-1] * N

    def aug(r, seen):
        for c in range(N):
            if ok[r][c] and not seen[c]:
                seen[c] = True
                if match[c] < 0 or aug(match[c], seen):
                    match[c] = r
                    return True
        return False
    return all(aug(r, [False] * N) for r in range(N))


def valid(pat):
    for v in range(5):
        sv = {2 + k for k in ck.STARS[v]}
        if has_pm([[pat[r][c] == K_ or pat[r][c] in sv for c in range(N)] for r in range(N)]):
            return False
    for T in ck.MATCHINGS + ck.TRIANGLES:
        tl = {2 + k for k in T}
        if not any(all(pat[r][s[r]] == K_ or pat[r][s[r]] in tl for r in range(N))
                   and tl <= {pat[r][s[r]] for r in range(N)} for s in PERMS):
            return False
    return True


def fails(pat, cs, p):
    out = 0
    for Y in YS:
        A = [[cs[r][c] if pat[r][c] == K_ else 1 if (pat[r][c] >= 2 and pat[r][c] - 2 in Y) else 0
              for c in range(N)] for r in range(N)]
        if det_mod(A, p) == 0:
            out += 1
    return out


def main():
    rows = json.load(open(sys.argv[1]))
    rng = random.Random(int(sys.argv[2]))
    limit = float(sys.argv[3])
    pat = [[(2 + ck.EIDX[(int(x[1]), int(x[2]))]) if isinstance(x, str) and x.startswith("w")
            else (E_ if float(x) == 0 else K_) for x in row] for row in rows]
    assert valid(pat)
    cs = [[rng.randint(2, 10 ** 6) for _ in range(N)] for _ in range(N)]
    cur = fails(pat, cs, P1)
    best = cur
    t0 = time.time()
    it = nvalid = nacc = 0
    print("start: %d failing" % cur, flush=True)
    while time.time() - t0 < limit:
        it += 1
        moves = []
        for _ in range(1 if rng.random() < 0.6 else 2):
            r, c = rng.randrange(N), rng.randrange(N)
            moves.append((r, c, pat[r][c]))
            pat[r][c] = rng.choice([l for l in range(12) if l != pat[r][c]])
        if not valid(pat):
            for r, c, o in reversed(moves):
                pat[r][c] = o
            continue
        nvalid += 1
        f = fails(pat, cs, P1)
        if f <= cur or rng.random() < 0.02:
            nacc += 1
            cur = f
            if f < best:
                best = f
                print("it %d: %d failing (%.0f s)" % (it, f, time.time() - t0), flush=True)
            if f == 0 and fails(pat, cs, P2) == 0:
                out = [[cs[r_][c_] if l == K_ else 0 if l == E_ else "w%d%d" % ck.EDGES[l - 2]
                        for c_, l in enumerate(row)] for r_, row in enumerate(pat)]
                fn = "solutions/e59d_local_%s.json" % sys.argv[2]
                json.dump(out, open(fn, "w"))
                print("HIT written to", fn, flush=True)
                return
        else:
            for r, c, o in reversed(moves):
                pat[r][c] = o
    print("time limit: best %d, current %d, %d iterations, %d valid, %d accepted" % (best, cur, it, nvalid, nacc))


main()
