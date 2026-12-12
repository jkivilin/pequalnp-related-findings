#!/usr/bin/env python3
"""Project 156: numerical checks for post 20340199 (floating point).

N1  Parameters: theta = arccos(2/r - 1), beta = 1 - 2 theta/pi, cot(theta) = (2 - r)/(2 sqrt(r - 1)).
N2  The pair form: z = (a - b) conj(J_t(a) - J_t(b)) has Re z >= 0 and |Im z| <= kappa_t Re z,
    kappa_t = (2 - t)/(2 sqrt(t - 1)); random complex pairs and a search for the worst ratio.
N3  Sector contraction: || exp(-w Delta) f ||_r <= || f ||_r on Z_3^3 for |arg w| <= theta
    (random complex f and w); a search for violations outside the sector.
N4  BAB: row sums 2/3 (exact count on Z_3^4); the resulting constant 8.
N5  Fourth moments: E(a + G)^4 <= (a^2 + 6 E G^2)^2 for mean-zero G on three points, and
    ||Q||_4^2 <= 6^h ||Q||_2^2 for random functions of degree <= h on Z_3^5.
N6  The Bernstein quantity on L^r: sup ||Delta R||_r / ||R||_r over functions of degree <= D on
    Z_3^5 (random search with local improvement), against D^(1+beta) and D^2."""
import itertools, math, random
import numpy as np
from scipy.optimize import linprog
rng = np.random.default_rng(156); random.seed(156)

print("N1")
for p in (2.1, 2.5, 8 / 3, 3.0, 3.5, 3.9):
    r = p / 2; th = math.acos(2 / r - 1); beta = 1 - 2 * th / math.pi
    assert abs(1 / math.tan(th) - (2 - r) / (2 * math.sqrt(r - 1))) < 1e-12
    print(f"  p = {p:.4f}: r = {r:.4f}, theta = {th / math.pi:.4f} pi, beta = {beta:.4f}, Szego exponent (2 pi - 2 theta)/pi = {2 - 2 * th / math.pi:.4f} = 1 + beta")

print("N2")
def J(a, t): return 0 if a == 0 else abs(a) ** (t - 2) * a
for t in (1.05, 4 / 3, 1.5, 1.9, 2.0):
    kap = (2 - t) / (2 * math.sqrt(t - 1)); worst = 0.0
    for _ in range(200000):
        a = complex(rng.normal(), rng.normal()) * 10 ** rng.uniform(-2, 2); b = complex(rng.normal(), rng.normal()) * 10 ** rng.uniform(-2, 2)
        if rng.random() < 0.3: b = a * (1 + 1e-3 * complex(rng.normal(), rng.normal()))
        z = (a - b) * np.conj(J(a, t) - J(b, t))
        assert z.real >= -1e-12 * abs(z)
        if z.real > 0: worst = max(worst, abs(z.imag) / z.real)
    assert worst <= kap * (1 + 1e-6) + 1e-9
    print(f"  t = {t:.4f}: 200,000 pairs, Re >= 0, largest |Im|/Re = {worst:.5f} <= kappa = {kap:.5f}")

print("N3")
l = 3; pts = list(itertools.product(range(3), repeat=l)); n = len(pts); idx = {x: i for i, x in enumerate(pts)}
A = np.zeros((n, n))
for x in pts:
    for i in range(l):
        for v in range(3):
            y = list(x); y[i] = v; A[idx[x], idx[tuple(y)]] += 1 / (3 * l)
Delta = l * (np.eye(n) - A); ev, V = np.linalg.eigh(Delta)
def semi(w): return (V * np.exp(-w * ev)) @ V.T
for p in (2.5, 8 / 3, 3.5):
    r = p / 2; th = math.acos(2 / r - 1); worst = 0.0; viol = 0.0
    for _ in range(4000):
        f = rng.normal(size=n) + 1j * rng.normal(size=n)
        if rng.random() < 0.5: f = f * (rng.random(n) < 0.15)
        if not np.any(f): continue
        w = rng.uniform(0.01, 3) * np.exp(1j * rng.uniform(-th, th))
        worst = max(worst, (np.abs(semi(w) @ f) ** r).sum() / (np.abs(f) ** r).sum())
        w2 = rng.uniform(0.01, 1) * np.exp(1j * rng.choice([-1, 1]) * rng.uniform(th + 0.05, math.pi / 2))
        viol = max(viol, (np.abs(semi(w2) @ f) ** r).sum() / (np.abs(f) ** r).sum())
    assert worst <= 1 + 1e-9
    print(f"  p = {p:.4f}: inside the sector the largest ratio of r-th power norms is {worst:.6f} <= 1; outside the sector a ratio {viol:.4f} was found")

print("N4")
l = 4; pts4 = list(itertools.product(range(3), repeat=l)); rows = set()
for x in pts4:
    if sum(x) % 3 == 0: continue
    stay = 0
    for i in range(l):
        for v in range(3):
            y = list(x); y[i] = v
            if sum(y) % 3 != 0: stay += 1
    rows.add(stay / (3 * l))
print(f"  Z_3^4: row sums of BAB: {sorted(rows)} (= 2/3); with K D^(1+beta)/l <= 1/6: ||B R|| <= 3 ||S R|| + ||R||/2, so ||R|| <= 8 ||S R||")

print("N5")
for _ in range(100000):
    g = rng.normal(size=3); g -= g.mean(); a = rng.normal() * 10 ** rng.uniform(-1, 1)
    assert ((a + g) ** 4).mean() <= (a * a + 6 * (g * g).mean()) ** 2 * (1 + 1e-12)
    assert np.abs(g).max() <= math.sqrt(2) * math.sqrt((g * g).mean()) * (1 + 1e-12)
def lowdeg(l, D, real=True):
    F = np.zeros((3,) * l, dtype=complex)
    for al in itertools.product(range(3), repeat=l):
        if sum(1 for x in al if x) <= D: F[al] = rng.normal() + 1j * rng.normal()
    f = np.fft.ifftn(F) * F.size
    return f.real if real else f
worst = {}
for h in (1, 2, 3):
    w = 0.0
    for _ in range(300):
        f = lowdeg(5, h); w = max(w, math.sqrt((f ** 4).mean()) / (f ** 2).mean())
    worst[h] = w; assert w <= 6 ** h
print("  one coordinate: E(a + G)^4 <= (a^2 + 6 E G^2)^2 on 100,000 random cases (and max |G| <= sqrt 2 ||G||_2); "
      + "; ".join(f"degree {h}: largest ||Q||_4^2/||Q||_2^2 = {worst[h]:.2f} <= 6^{h} = {6 ** h}" for h in worst))

print("N6")
l = 5; shape = (3,) * l
supp = np.zeros(shape)
for al in itertools.product(range(3), repeat=l): supp[al] = sum(1 for x in al if x)
def ratio(F, r):
    f = np.fft.ifftn(F) * F.size; g = np.fft.ifftn(F * supp) * F.size
    return ((np.abs(g) ** r).mean() / (np.abs(f) ** r).mean()) ** (1 / r)
for p in (8 / 3, 3.5):
    r = p / 2; beta = 1 - 2 * math.acos(2 / r - 1) / math.pi; out = []
    for D in (1, 2, 3, 4):
        mask = supp <= D; best = 0.0
        for start in range(6):
            F = (rng.normal(size=shape) + 1j * rng.normal(size=shape)) * mask; cur = ratio(F, r)
            step = 0.5
            for it in range(1500):
                G = F + step * (rng.normal(size=shape) + 1j * rng.normal(size=shape)) * mask * (rng.random(shape) < 0.1)
                val = ratio(G, r)
                if val > cur: F, cur = G, val
                elif it % 300 == 299: step *= 0.5
            best = max(best, cur)
        out.append(f"D = {D}: {best:.3f} (D^(1+beta) = {D ** (1 + beta):.3f}, D^2 = {D * D})")
    print(f"  p = {p:.4f}, Z_3^5, largest ||Delta R||_r / ||R||_r found: " + "; ".join(out))

