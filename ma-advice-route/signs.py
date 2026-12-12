#!/usr/bin/env python3
"""Project 230 (posts 20351731, 20351750): exact small-field checks (self-contained).

Field GF(2^n), n = 10, 12; chi(f) = (-1)^Tr(f(x)), with value 0 for f at a pole.
 Y1  Artin-Schreier equivalence: for random rational g over the field, chi(f + g^2 + g + c) = +-chi(f) off the poles.
 Y2  Dictionary inner products: for random pairs of inequivalent low-degree rational functions (and against linear
     characters), |E chi(f - f')| <= (deg bound) * 2^(-n/2); the observed maximum of |E| * 2^(n/2) / (total degree).
 Y3  The target F = chi(X^(2^t + 1)): its correlation with chi(f + aX) for low-degree rational f and all a:
     at most (2^t + deg f + 1) 2^(-n/2).
 Y4  The dichotomy: correlation with quadratic phases.  For signs of reduced polynomials with an exponent of binary
     weight >= 3 (X^7, X^11 + X^3, X^13, ...) and of rational functions with a pole (1/X, 1/(X^3 + X + 1) ...):
     the largest |correlation| with 3000 random quadratic forms and with the forms Tr(c X^(1+2^b) + a X), against D 2^(-n/4).
     For exponents of weight <= 2 the sign is itself a quadratic phase (degree check on the Boolean function).
 Y5  Exceptional shifts for X^7 and X^11: the number of shifts a for which f(X + a) + f(X) + lambda X is Artin-Schreier
     trivial for some lambda (detected by |E_x chi(...)| = 1), against 2 D^2.
 Y6  The exponent arithmetic of the two Gram estimates."""
import itertools, random
import numpy as np
random.seed(230); np.random.seed(230)

class GF:
    def __init__(self, n):
        self.n = n; self.N = 1 << n
        for low in range(1, self.N, 2):
            mod = self.N | low
            if self._irreducible(mod): break
        self.mod = mod; g = None
        for cand in range(2, self.N):
            if self._order_full(cand): g = cand; break
        exp = np.zeros(2 * self.N, dtype=np.int64); log = np.zeros(self.N, dtype=np.int64); x = 1
        for i in range(self.N - 1): exp[i] = x; log[x] = i; x = self._mul(x, g)
        exp[self.N - 1:2 * self.N - 2] = exp[:self.N - 1]; self.exp, self.log = exp, log
        xs = np.arange(self.N); self.xs = xs; inv = np.zeros(self.N, dtype=np.int64); inv[1:] = exp[(self.N - 1 - log[1:]) % (self.N - 1)]; self.inv = inv
        tr = np.zeros(self.N, dtype=np.int64); y = xs.copy()
        for _ in range(n): tr ^= y; y = self.mul(y, y)
        assert set(np.unique(tr)) == {0, 1}; self.tr = tr
    def _mul(self, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> self.n: a ^= self.mod
        return r
    def _irreducible(self, mod):
        self.mod = mod; y = 2
        for i in range(1, self.n + 1):
            y = self._mul(y, y)
            if i < self.n and self.n % i == 0 and y == 2: return False
        return y == 2
    def _order_full(self, c):
        x = 1
        for i in range(1, self.N):
            x = self._mul(x, c)
            if x == 1: return i == self.N - 1
        return False
    def mul(self, a, b):
        a = np.asarray(a, dtype=np.int64); b = np.asarray(b, dtype=np.int64); out = self.exp[self.log[a] + self.log[b]]; return np.where((a == 0) | (b == 0), 0, out)
    def pw(self, a, e):
        a = np.asarray(a, dtype=np.int64); out = self.exp[(self.log[a] * (e % (self.N - 1))) % (self.N - 1)]; return np.where(a == 0, 0 if e > 0 else 0, out)
    def poly(self, coeffs, x):
        """coeffs: dict exponent -> field element."""
        acc = np.zeros_like(np.asarray(x, dtype=np.int64))
        for e, c in coeffs.items(): acc ^= self.mul(c, self.pw(x, e)) if e > 0 else np.full_like(acc, c)
        return acc
    def rational(self, num, den, x):
        d = self.poly(den, x); return self.mul(self.poly(num, x), self.inv[d]), d == 0
    def chi(self, vals): return 1 - 2 * self.tr[vals]
def rand_poly(K, deg, monic_top=True):
    c = {e: random.randrange(K.N) for e in range(deg + 1) if random.random() < 0.6}; c[deg] = random.randrange(1, K.N); return c
def reduced_odd(K, deg):
    c = {e: random.randrange(1, K.N) for e in range(1, deg + 1, 2) if random.random() < 0.6}; c[deg if deg % 2 else deg - 1] = random.randrange(1, K.N); return c

for n in (10, 12):
    K = GF(n); xs = K.xs; q2 = 2.0 ** (-n / 2); print(f"n = {n}")
    # Y1
    ok = True
    for _ in range(40):
        f, pf = K.rational(rand_poly(K, 2), rand_poly(K, 3), xs); g, pg = K.rational(rand_poly(K, 2), rand_poly(K, 2), xs); c = random.randrange(K.N)
        f2 = f ^ K.mul(g, g) ^ g ^ c; good = ~(pf | pg); prod = (K.chi(f) * K.chi(f2))[good]; ok &= abs(prod.sum()) == good.sum()
    print(f"  Y1: chi(f + g^2 + g + c) = +-chi(f) off the poles in 40 random cases: {ok}")
    # Y2: random reduced rational functions: odd polynomial part plus simple poles
    worst = 0.0
    def rand_reduced():
        polyp = reduced_odd(K, random.choice((1, 3, 5))); roots = random.sample(range(K.N), random.randint(0, 2)); vals = K.poly(polyp, xs); pole = np.zeros(K.N, dtype=bool)
        for rho in roots: vals = vals ^ K.mul(random.randrange(1, K.N), K.inv[xs ^ rho]); pole |= xs == rho
        deg = max(polyp) + len(roots); return vals, pole, deg, (tuple(sorted(polyp.items())), tuple(roots))
    for _ in range(300):
        f1, p1, d1, k1 = rand_reduced(); f2, p2, d2, k2 = rand_reduced()
        if k1[1] == k2[1] and k1[0] == k2[0]: continue
        # make sure the difference is not linear-trivial: both reduced with odd parts; identical only if equal
        good = ~(p1 | p2); val = abs(float((K.chi(f1 ^ f2))[good].sum())) / K.N
        worst = max(worst, val / ((d1 + d2 + 2) * q2))
    print(f"  Y2: 300 random pairs of distinct reduced rational functions: largest |E chi(f - f')| / ((deg f + deg f' + 2) 2^(-n/2)) = {worst:.3f}")
    # Y3
    for t in (2, 3):
        e = 2 ** t + 1; Fv = K.chi(K.pw(xs, e)); worst = 0.0
        for _ in range(60):
            f, pf, d, _k = rand_reduced()
            for a in random.sample(range(K.N), 40):
                val = abs(float((Fv * K.chi(f ^ K.mul(a, xs)))[~pf].sum())) / K.N; worst = max(worst, val / ((e + d + 1) * q2))
        allwalsh = max(abs(float((Fv * K.chi(K.mul(a, xs))).sum())) / K.N for a in range(0, K.N, 7))
        print(f"  Y3: F = chi(X^{e}): against chi(f + aX), largest correlation / ((2^t + 1 + deg f + 1) 2^(-n/2)) = {worst:.3f}; against linear characters alone: {allwalsh / q2:.2f} * 2^(-n/2) (2^t = {2 ** t})")
    # Y4
    bits = np.array([[(x >> i) & 1 for i in range(n)] for x in range(K.N)], dtype=np.int64)
    def random_quadratic_signs(count):
        out = []
        for _ in range(count):
            Qm = np.triu(np.random.randint(0, 2, size=(n, n))); v = (bits @ Qm * bits).sum(axis=1) & 1; out.append(1 - 2 * v)
        return out
    quads = random_quadratic_signs(3000 if n == 10 else 800)
    gold = [K.chi(K.mul(random.randrange(1, K.N), K.pw(xs, 1 + 2 ** b)) ^ K.mul(random.randrange(K.N), xs)) for b in range(1, n) for _ in range(20)]
    tests = {"X^7": (K.pw(xs, 7), 7), "X^11 + c X^3": (K.pw(xs, 11) ^ K.mul(5, K.pw(xs, 3)), 11), "X^13": (K.pw(xs, 13), 13), "1/X": (K.inv[xs], 1), "1/(X^3+X+1)": (K.inv[K.pw(xs, 3) ^ xs ^ 1], 3), "X^7 + 1/X": (K.pw(xs, 7) ^ K.inv[xs], 8)}
    for name, (vals, D) in tests.items():
        s = K.chi(vals).astype(np.float64); mx = max(abs(float((s * qd).sum())) / K.N for qd in quads + gold)
        print(f"  Y4: {name}: largest correlation with {len(quads)} random quadratic phases and {len(gold)} trace quadratics = {mx:.4f} = {mx / (D * 2 ** (-n / 4)):.3f} * D 2^(-n/4)")
        assert mx <= D * 2 ** (-n / 4)
    for name, vals in {"X^3 + c X^5 + a X": K.pw(xs, 3) ^ K.mul(9, K.pw(xs, 5)) ^ K.mul(3, xs), "X^9": K.pw(xs, 9)}.items():
        tab = K.tr[vals].copy()
        for i in range(n):
            tab = tab.reshape(-1, 2, 1 << i); tab[:, 1, :] ^= tab[:, 0, :]; tab = tab.reshape(-1)
        deg = max(bin(x).count("1") for x in np.nonzero(tab)[0]); print(f"  Y4: Tr({name}) has algebraic degree {deg} as a Boolean function (a quadratic phase)")
        assert deg <= 2
    # Y5
    if n == 10:
        for e in (7, 11):
            fx = K.pw(xs, e); exc = 0
            for a_ in range(1, K.N):
                d = fx ^ K.pw(xs ^ a_, e); sgn = K.chi(d).astype(np.int64)
                # Artin-Schreier trivial after adding some lambda X  <=>  the sign is +-(a linear character): Walsh transform has an entry of modulus 2^n
                w = sgn.copy()
                # fast Walsh-Hadamard over the additive group in bit coordinates; linear characters Tr(lambda x) are exactly the Walsh characters
                h_ = 1
                while h_ < K.N:
                    w = w.reshape(-1, 2, h_); w = np.concatenate([w[:, 0, :] + w[:, 1, :], w[:, 0, :] - w[:, 1, :]], axis=1).reshape(-1); h_ *= 2
                exc += int(np.abs(w).max() == K.N)
            print(f"  Y5: f = X^{e}: shifts a != 0 for which f(X+a) + f(X) + lambda X is trivial for some lambda: {exc} (bound 2 D^2 = {2 * e * e})")
            assert exc <= 2 * e * e
print("Y6: Gram exponents (in units of h, ignoring polynomial factors): 20351731: sqrt(S J) delta: (n - h + h/3)/2 - n/2 = -h/3; projection S 2^(2t - n): -h + 2h/5 = -3h/5.")
print("    20351750: sqrt(S J) D 2^(-n/2): (-h + h/3 + h/16)/2 + h/16 = -23h/96; Walsh part S m^2 2^(-(n - h/8)): -7h/8; rational part J m^2 2^(-2h): h/3 + h/16 - 2h = -77h/48; triples: 3 C(n,2) = 1.5 n^2 > n^2.")
