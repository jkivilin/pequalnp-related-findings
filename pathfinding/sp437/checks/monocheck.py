# Explicit construction check for Lemma S(iii): build P^g_rho as a set of F_2 monomials (bitmasks)
# by the recursion (window polynomials = sum_i c_i e_i(x_{S_j}), products multilinearised),
# then compare with the exact evaluation of lemS.py on ALL x in {0,1}^p, and check the degree.
import os, sys, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lemS import Lemma, hvals, solve_window
from fractions import Fraction as Fr

def esym(vars_, i):
    return {sum(1 << v for v in c) for c in itertools.combinations(vars_, i)}

def add(P, Q):
    return P ^ Q

def mul(P, Q):
    out = set()
    for a in P:
        for b in Q:
            out ^= {a | b}
    return out

def winpoly(vars_, a, L, f):
    c = solve_window(a, L, f)
    P = set()
    for i, ci in enumerate(c):
        if ci:
            P ^= esym(vars_, i)
    return P

def build(lem, rho, g):
    p, J, V, n = lem.p, lem.J, lem.V, lem.n
    h = hvals(p, rho)
    S = [[i for i in range(p) if h[i] < n[j]] for j in range(J + 1)]
    if J == 0:
        return winpoly(S[0], 0, lem.R, g)
    E = [winpoly(S[J], 0, V[J], lambda y, v=v: int(y == v)) for v in range(V[J] + 1)]
    for j in range(J - 1, 0, -1):
        newE = []
        for v in range(V[j] + 1):
            tot = set()
            for u in range(V[j + 1] + 1):
                lo, hi = lem.win[(j, u)]
                if hi < lo or not (lo <= v <= hi): continue
                tot ^= mul(E[u], winpoly(S[j], lo, hi - lo, lambda y, v=v: int(y == v)))
            newE.append(tot)
        E = newE
    tot = set()
    for u in range(V[1] + 1):
        lo, hi = lem.win[(0, u)]
        if hi < lo: continue
        tot ^= mul(E[u], winpoly(S[0], lo, hi - lo, g))
    return tot

def evalpoly(P, xmask):
    return sum(1 for m in P if m & xmask == m) & 1

rng = random.Random(7)
for (p, kk, R, b, s) in [(13, 2, 6, 2, Fr(1, 10)), (11, 2, 5, 2, Fr(1, 10)), (13, 2, 7, 3, Fr(1, 10))]:
    lem = Lemma(p, kk, R, b, s)
    for trial in range(4):
        rho = [rng.randrange(p) for _ in range(kk)]
        t = rng.randint(0, R + 1)
        g = lambda y, t=t: int(y >= t)
        P = build(lem, rho, g)
        deg = max((bin(m).count("1") for m in P), default=0)
        h = hvals(p, rho)
        mism = 0; good_wrong = 0; cnt = 0
        for xmask in range(1 << p):
            w0 = bin(xmask).count("1")
            if w0 > R: continue
            ws = [sum(1 for i in range(p) if (xmask >> i) & 1 and h[i] < lem.n[j]) for j in range(lem.J + 1)]
            val = evalpoly(P, xmask)
            cnt += 1
            mism += val != lem.evaluate(ws, g, "t%d" % t)
            good_wrong += lem.good(ws) and val != g(w0)
        print("p=%d kk=%d R=%d b=%d s=%s J=%d t=%d: monomials=%d deg=%d (bound %d) | x checked=%d, "
              "explicit != recursion-eval: %d, wrong on good event: %d" %
              (p, kk, R, b, s, lem.J, t, len(P), deg, lem.deg, cnt, mism, good_wrong))
