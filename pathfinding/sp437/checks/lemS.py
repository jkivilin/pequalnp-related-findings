# Toy check of Lemma S (sparse-input one-hot recursion), PROOF.md Section 3.
# The polynomial P^g_rho is evaluated EXACTLY at x: every window polynomial is
# sum_i c_i e_i(x restricted to S_j), and e_i(y) = C(|y|, i) mod 2, so the value of
# P^g_rho(x) depends only on the level weights w_0..w_J; products/sums are taken mod 2.
# Exhaustive over x: for fixed rho, x is described by how many of its ones fall in each
# "depth class" d(i) = max{j : h(i) < n_j}; every count vector is checked once.
# ratio b = 16 is the lemma's; b = 2 and shrunk deltas (scale s < 1) make the windows
# smaller than the range, so the case analysis is actually exercised.
import math, random, itertools, sys
from fractions import Fraction as Fr
from math import comb

def solve_window(a, L, f):
    # coefficients c_0..c_L over F_2 with sum_i c_i C(a+u, i) = f(a+u) mod 2, u = 0..L
    M = [[comb(a + u, i) & 1 for i in range(L + 1)] + [f(a + u) & 1] for u in range(L + 1)]
    n = L + 1; r = 0
    for col in range(n):
        piv = next((i for i in range(r, n) if M[i][col]), None)
        assert piv is not None, "singular window matrix"   # det = 1 (Lemma W)
        M[r], M[piv] = M[piv], M[r]
        for i in range(n):
            if i != r and M[i][col]:
                M[i] = [x ^ y for x, y in zip(M[i], M[r])]
        r += 1
    return [M[i][n] for i in range(n)]

def evalwin(a, coeffs, w):
    return sum(c * (comb(w, i) & 1) for i, c in enumerate(coeffs)) & 1

def rat(x):  # round a positive real UP to a rational with denominator 1000
    return Fr(math.ceil(x * 1000), 1000)

class Lemma:
    def __init__(self, p, kk, R, b=16, s=Fr(1)):
        self.p, self.kk, self.R, self.b = p, kk, R, b
        n = [p]; Rj = [Fr(R)]
        J = 0
        if R > kk:
            j = 0
            while True:
                j += 1
                nj = -(-p // b ** j)
                n.append(nj); Rj.append(Fr(R * nj, p))
                if Rj[-1] <= kk:
                    J = j; break
        self.J, self.n, self.Rj = J, n, Rj
        self.delta = [Fr(0)] + [s * rat(5 * math.sqrt(kk * Rj[j]) + 2 * kk) for j in range(1, J + 1)]
        V = [R] + [min(R, math.ceil(Rj[j] + self.delta[j]) - 1) for j in range(1, J + 1)]  # w_j <= |x| <= R always
        self.V = V
        self.lam = [Fr(n[j], n[j + 1]) for j in range(J)]
        self.Delta = [self.delta[j] + self.lam[j] * self.delta[j + 1] for j in range(J)]
        # windows: for level j < J and u in [0, V_{j+1}], integers y in [0, V_j] with |y - lam u| < Delta
        self.win = {}
        for j in range(J):
            for u in range(V[j + 1] + 1):
                c = self.lam[j] * u
                lo = max(0, math.floor(c - self.Delta[j]) + 1)
                hi = min(V[j], math.ceil(c + self.Delta[j]) - 1)
                self.win[(j, u)] = (lo, hi)
        # degree bound: V_J + sum_j max window length - 1
        self.deg = V[J] + sum(max([hi - lo for (lo, hi) in (self.win[(j, u)] for u in range(V[j + 1] + 1)) if hi >= lo] + [0])
                              for j in range(J))
        self.cache = {}

    def coeffs(self, key, a, L, f):
        if key not in self.cache:
            self.cache[key] = solve_window(a, L, f)
        return self.cache[key]

    def evaluate(self, ws, g, gname):
        # ws[j] = weight of x on S_j; returns P^g_rho(x) (exact polynomial value)
        J, V = self.J, self.V
        if J == 0:
            c = self.coeffs(("base0", gname), 0, self.R, g)
            return evalwin(0, c, ws[0])
        E = [evalwin(0, self.coeffs(("baseJ", v), 0, V[J], lambda y, v=v: int(y == v)), ws[J]) for v in range(V[J] + 1)]
        for j in range(J - 1, 0, -1):
            newE = []
            for v in range(V[j] + 1):
                tot = 0
                for u in range(V[j + 1] + 1):
                    if not E[u]: continue
                    lo, hi = self.win[(j, u)]
                    if hi < lo or not (lo <= v <= hi): continue   # G = 0 on this window
                    c = self.coeffs(("w", j, u, v), lo, hi - lo, lambda y, v=v: int(y == v))
                    tot ^= evalwin(lo, c, ws[j])
                newE.append(tot)
            E = newE
        tot = 0
        for u in range(V[1] + 1):
            if not E[u]: continue
            lo, hi = self.win[(0, u)]
            if hi < lo: continue
            c = self.coeffs(("top", u, gname), lo, hi - lo, g)
            tot ^= evalwin(lo, c, ws[0])
        return tot

    def good(self, ws):
        for j in range(1, self.J + 1):
            mu = Fr(ws[0] * self.n[j], self.p)
            if not abs(ws[j] - mu) < self.delta[j]:
                return False
        return True

def hvals(p, rho):
    return [sum(r * pow(i, l, p) for l, r in enumerate(rho)) % p for i in range(p)]

def check_all_x(lem, rho, gs):
    # exhaustive over all x in {0,1}^p with |x| <= R, grouped by depth-class counts
    p, J, n = lem.p, lem.J, lem.n
    h = hvals(p, rho)
    depth = [max(j for j in range(J + 1) if h[i] < n[j]) for i in range(p)]
    size = [depth.count(d) for d in range(J + 1)]
    nx = goodx = bad_on_good = 0; badx = 0
    def rec(d, left, cnt):
        nonlocal nx, goodx, bad_on_good, badx
        if d < 0:
            ws = [sum(cnt[dd] for dd in range(j, J + 1)) for j in range(J + 1)]
            mult = 1
            for dd in range(J + 1): mult *= comb(size[dd], cnt[dd])
            nx += mult
            if lem.good(ws):
                goodx += mult
                for gname, g in gs:
                    if lem.evaluate(ws, g, gname) != g(ws[0]):
                        bad_on_good += mult; break
            else:
                badx += mult
            return
        for c in range(min(size[d], left) + 1):
            cnt[d] = c
            rec(d - 1, left - c, cnt)
        cnt[d] = 0
    rec(J, lem.R, [0] * (J + 1))
    return nx, goodx, bad_on_good, badx

def gfamily(R, rng):
    gs = [("thr%d" % t, (lambda y, t=t: int(y >= t))) for t in range(0, R + 2)]
    for r in range(3):
        tab = [rng.randint(0, 1) for _ in range(R + 1)]
        gs.append(("rand%d" % r, (lambda y, tab=tab: tab[y] if 0 <= y < len(tab) else 0)))
    return gs

if __name__ == "__main__":
    rng = random.Random(437)
    print("Part A: exhaustive over x (|x| <= R), sampled rho; 'fail' = wrong output on the good event (must be 0)")
    print("p kk R b s | J deg  | rhos  pairs(rho,x)  good  fail  badfrac  boundJ2^-(kk+1)")
    configs = [(17, 2, 6, 16, 1), (17, 4, 8, 16, 1), (31, 2, 8, 16, 1), (31, 4, 10, 16, 1), (61, 2, 12, 16, 1),
               (61, 4, 12, 16, 1),
               (17, 2, 8, 2, Fr(1, 10)), (31, 2, 10, 2, Fr(1, 10)), (61, 2, 12, 2, Fr(1, 10)),
               (61, 4, 12, 2, Fr(1, 20)), (31, 4, 10, 2, Fr(1, 20)), (61, 2, 14, 4, Fr(1, 10))]
    for (p, kk, R, b, s) in configs:
        lem = Lemma(p, kk, R, b, Fr(s))
        gs = gfamily(R, rng)
        nrho = 40
        tot = [0, 0, 0, 0]
        for _ in range(nrho):
            rho = [rng.randrange(p) for _ in range(kk)]
            r = check_all_x(lem, rho, gs)
            tot = [a + c for a, c in zip(tot, r)]
        bound = lem.J * 2.0 ** (-(kk + 1))
        print(p, kk, R, b, s, "|", lem.J, "%d(min with R: %d)" % (lem.deg, min(lem.deg, R)), "|", nrho, tot[0], tot[1], tot[2], "%.4f" % (tot[3] / tot[0]),
              "%.4f" % bound if s == 1 else "(s<1: n/a)")
    print()
    print("Part B: Pr over ALL rho of the bad event, for fixed x (lemma's deltas, b = 16)")
    for (p, kk, R) in [(17, 2, 6), (61, 2, 12), (61, 2, 30), (17, 4, 8)]:
        lem = Lemma(p, kk, R)
        worst = 0
        xs = [list(range(R)), list(range(0, p, max(1, p // R)))[:R], rng.sample(range(p), R)]
        for X in xs:
            badc = 0; tot = 0
            for rho in itertools.product(range(p), repeat=kk):
                h = hvals(p, rho)
                ws = [sum(1 for i in X if h[i] < lem.n[j]) for j in range(lem.J + 1)]
                tot += 1; badc += (not lem.good(ws))
            worst = max(worst, badc / tot)
        print("p=%d kk=%d R=%d J=%d: max over 3 x of Pr_rho[bad] = %.5f, bound J*2^-(kk+1) = %.5f" %
              (p, kk, R, lem.J, worst, lem.J * 2.0 ** (-(kk + 1))))
