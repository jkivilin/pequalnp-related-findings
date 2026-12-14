#!/usr/bin/env python3
"""Project 269, card 40af0ff4b1e3 (self-contained; python3 -I window.py).
Triangular verifier: A_j inside the tail {j..m-1}; a group G with least column a is feasible at error e iff
|intersection of its A_j| >= m - a - e.  OPT = fewest groups (answers) covering all columns.
Window recurrence: state (a, S), a = least uncovered column, S = set of already covered columns among a+1..a+e.
  C(a, S) = 1 + min over Y inside {a+1..min(a+e, m-1)} minus S with {a} + Y feasible of C(next state),
  C = 0 when no column is uncovered.
Checks: (i) C(0, {}) == brute-force minimum over all partitions, exhaustively for m <= 5 and on random instances
up to m = 9; (ii) the recurrence that only allows blocks of consecutive columns (as proposed in the card's thread)
is compared too, and the first instance where it is wrong is printed."""
import itertools, random, functools, sys
pc = lambda x: bin(x).count("1")
def brute(A, m, e):
    INF = 99; inter = [0] * (1 << m); inter[0] = (1 << m) - 1; feas = [False] * (1 << m)
    for G in range(1, 1 << m):
        low = (G & -G).bit_length() - 1
        inter[G] = inter[G & (G - 1)] & A[low]
        feas[G] = pc(inter[G]) >= m - low - e
    f = [INF] * (1 << m); f[0] = 0
    for S in range(1, 1 << m):
        low = S & -S; rest = S ^ low; T = rest
        while True:
            G = T | low
            if feas[G] and f[S ^ G] + 1 < f[S]: f[S] = f[S ^ G] + 1
            if T == 0: break
            T = (T - 1) & rest
    return f[(1 << m) - 1]
def window(A, m, e, consecutive=False):
    INF = 99; states = 0
    @functools.lru_cache(maxsize=None)
    def C(a, S):                     # S: bitmask over offsets 1..e (bit t-1 <-> column a+t)
        nonlocal states
        states += 1
        hi = min(a + e, m - 1)
        free = [t for t in range(1, hi - a + 1) if not S >> (t - 1) & 1]
        best = INF
        for r in range(len(free) + 1):
            for Y in itertools.combinations(free, r):
                if consecutive and list(Y) != list(range(1, r + 1)): continue
                inter = A[a]
                for t in Y: inter &= A[a + t]
                if pc(inter) < m - a - e: continue
                cov = S
                for t in Y: cov |= 1 << (t - 1)
                # next least uncovered column
                t = 1
                while cov >> (t - 1) & 1: t += 1
                na = a + t
                if na >= m: best = min(best, 1); continue
                best = min(best, 1 + C(na, cov >> t))
        return best
    return C(0, 0), states
def all_instances(m):
    opts = [[s << j for s in range(1 << (m - j))] for j in range(m)]
    return itertools.product(*opts)
cols = lambda G, m: [j for j in range(m) if G >> j & 1]
bad = tot = badc = 0; exc = None
for m in (1, 2, 3, 4, 5):
    for A in all_instances(m):
        for e in range(m + 1):
            b = brute(A, m, e); w, _ = window(A, m, e); c, _ = window(A, m, e, True)
            tot += 1; bad += b != w
            if c != b:
                badc += 1
                if exc is None: exc = (m, e, A, b, c)
print(f"exhaustive m <= 5: {tot} (instance, e) pairs; window recurrence differs from brute force in {bad}; "
      f"consecutive-block recurrence differs in {badc}")
if exc:
    m, e, A, b, c = exc
    print(f"  first instance where consecutive blocks are not enough: m = {m}, e = {e}, A = {[cols(a, m) for a in A]}: "
          f"true minimum {b}, consecutive-block recurrence {c if c < 99 else 'infeasible'}")
rng = random.Random(7); bad = tot = 0; inf = 0; mxs = 0
for _ in range(4000):
    m = rng.randint(6, 9); e = rng.randint(0, m)
    dens = rng.choice((0.5, 0.7, 0.9, 0.97))
    A = [sum((1 << i) for i in range(j, m) if rng.random() < dens) for j in range(m)]
    b = brute(A, m, e); w, st = window(A, m, e)
    tot += 1; bad += b != w; inf += b >= 99; mxs = max(mxs, st)
print(f"random m = 6..9: {tot} instances ({inf} infeasible, where both report infeasible); differences {bad}; "
      f"largest number of states visited {mxs}")
