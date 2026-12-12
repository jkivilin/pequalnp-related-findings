#!/usr/bin/env python3
"""Project 170: checks for the sample tradeoff of post 20342677.

T1  Exact, small universes (h = 8..12 seeds, w = 3..5, random and structured families F of
    w-sets): d(G) = min over J in F of |G \\ J| for a uniform w-set G.  Var(d) <= w/4, and with
    zeta = density of F: E d <= sqrt(w (1 - zeta)/(4 zeta)) <= sqrt(w/(4 zeta)).  Also the Doob
    increments along the reveal order have range at most 1 at every step.
T2  Covering: for random permutations cut into m blocks of w, the kept intersections with
    nearest members of F have total size m w - sum d(G_j); its mean is m (w - E d) (exact
    expectation against a sampled mean), so some permutation reaches the mean.
T3  Asymptotics: R(1 - zeta) -> 1; the threshold b < w (1 - o(1)) - h/(4m) = (1 - 1/(4 lambda)) w0.
T4  Tightness: polynomial evaluation with switched-off seeds leaves w0 - floor(h/(4m)) errors
    per rival; the four-block scheme has ceil(ceil(k/4)/floor(l/3)) - 1 errors against 3 w0/4."""
import itertools, math, random
from fractions import Fraction as Fr
random.seed(170)
print("T1")
cnt = 0; worst_var = Fr(0); worst_ratio = 0.0; worst_range = Fr(0)
for trial in range(60):
    h = random.randint(8, 12); w = random.randint(3, 5)
    allsets = [frozenset(c) for c in itertools.combinations(range(h), w)]
    mode = random.choice(("random", "sparse", "star"))
    if mode == "random": F = [J for J in allsets if random.random() < random.choice((0.02, 0.1, 0.4))]
    elif mode == "sparse": F = random.sample(allsets, random.randint(1, 4))
    else: F = [J for J in allsets if 0 in J and 1 in J]
    if not F: continue
    d = {G: min(len(G - J) for J in F) for G in allsets}
    N = len(allsets); mean = Fr(sum(d.values()), N); var = Fr(sum(v * v for v in d.values()), N) - mean * mean
    zeta = Fr(len(F), N)
    assert var <= Fr(w, 4)
    assert float(mean) <= math.sqrt(w * (1 - zeta) / (4 * zeta)) + 1e-12 if zeta < 1 else mean == 0
    worst_var = max(worst_var, var / Fr(w, 4)); worst_ratio = max(worst_ratio, float(mean) / math.sqrt(w / (4 * float(zeta))))
    # Doob increments: conditional expectations given a prefix and the next element
    if h <= 9:
        def cond(prefix):
            comp = [G for G in allsets if set(prefix) <= G]
            return Fr(sum(d[G] for G in comp), len(comp))
        for t in range(w):
            for prefix in itertools.combinations(range(h), t):
                vals = [cond(prefix + (a,)) for a in range(h) if a not in prefix]
                worst_range = max(worst_range, max(vals) - min(vals))
        assert worst_range <= 1
    cnt += 1
print(f"  {cnt} families: Var(d) <= w/4 (largest ratio {float(worst_var):.3f}); E d <= sqrt(w(1-zeta)/(4 zeta)); largest E d / sqrt(w/(4 zeta)) = {worst_ratio:.3f}; "
      f"largest range of conditional expectations over the next choice = {float(worst_range):.3f} <= 1")
print("T2")
h, w, m = 12, 3, 4; allsets = [frozenset(c) for c in itertools.combinations(range(h), w)]
F = [J for J in allsets if random.random() < 0.15]
d = {G: min(len(G - J) for J in F) for G in allsets}; mean = sum(d.values()) / len(allsets)
tot = 0; best = 0; trials = 20000
for _ in range(trials):
    perm = random.sample(range(h), h); s = sum(w - d[frozenset(perm[j * w:(j + 1) * w])] for j in range(m)); tot += s; best = max(best, s)
print(f"  h = {h}, w = {w}, m = {m}, density {len(F) / len(allsets):.3f}: expected survivors m (w - E d) = {m * (w - mean):.3f}; sampled mean {tot / trials:.3f}; best permutation {best}")
print("T3 / T4")
R = lambda dl: math.log2(1 + dl * (1 - dl) ** ((1 - dl) / dl))
for z in (0.1, 0.01, 0.001): print(f"  zeta = {z}: R(1 - zeta) = {R(1 - z):.4f}")
for (hl, k, l) in ((40, 10 ** 6, 100), (40, 10 ** 9, 1000)):
    h = 2 ** hl; w0 = k / l
    for lam in (0.5, 1.0):
        m = lam * h / w0; z = 1 / math.sqrt(w0); wv = w0 * R(1 - z) * 0.999
        bmax = wv - math.sqrt(wv / (4 * z)) - h / (4 * m)
        poly = math.ceil(k / l) - 1 - h / (4 * m)
        four = math.ceil(math.ceil(k / 4) / (l // 3)) - 1
        print(f"  w0 = {w0:.0e}, lambda = {lam}: errors per low must stay below {bmax:.1f} = {bmax / w0:.4f} w0 for the argument (limit {(1 - 1 / (4 * lam)):.4f} w0); "
              f"polynomial scheme leaves {poly:.1f} = {poly / w0:.4f} w0" + (f"; four-block scheme {four} = {four / w0:.4f} w0" if lam == 1.0 else ""))
