#!/usr/bin/env python3
"""Project 194 (post 20347074): exact small checks and the constants of the fitting side.

U1  Affine hashing: for a uniform affine map F_2^3 -> F_2^2 and any three distinct inputs, the three hashes
    are jointly uniform (all maps enumerated); so, given one input's hash, the others are pairwise
    independent and uniform.
U2  Symmetry with weights: for u positions with any labels and weights, conditional on a uniform random
    function making exactly k errors, the expected weighted error is (k/u) * (total weight), exactly.
U3  A library on a group of 6 addresses: random libraries of several sizes against all weighted
    assignments on at most 4 positions with weights 1..3 (51,216 assignments), tolerance 0.3.
U4  The leading constant: ((1+eta)/(1-eta)) (1 - H2(delta - 2 eta)) / (1 - H2(delta)) (1 - eps) < 1, the largest admissible
    eta for sample (delta, eps); the gate count H*P against (1+eta) t / l; and how large t must be before
    the library term polylog(t) t^(1 - eta/2) is below t / log t.
U5  The upper side's numbers: (7/8)^ceil(log2 m), and the union-bound exponent."""
import itertools, random
from fractions import Fraction as Fr
from math import log2, ceil, floor, comb
random.seed(194)
H2 = lambda x: 0.0 if x <= 0 or x >= 1 else -x * log2(x) - (1 - x) * log2(1 - x)
par = lambda x: bin(x).count("1") & 1

print("U1")
n, o = 3, 2; triples = list(itertools.combinations(range(1 << n), 3)); cnt = {tr: {} for tr in triples}
for rows in itertools.product(range(1 << n), repeat=o):
    for c in range(1 << o):
        h = [sum((par(rows[i] & x) ^ ((c >> i) & 1)) << i for i in range(o)) for x in range(1 << n)]
        for tr in triples:
            key = (h[tr[0]], h[tr[1]], h[tr[2]]); cnt[tr][key] = cnt[tr].get(key, 0) + 1
assert all(len(d) == 64 and len(set(d.values())) == 1 for d in cnt.values())
print(f"  all {len(triples)} triples of distinct inputs: the hash triple is uniform on its 64 values over the {(1 << n) ** o * (1 << o)} affine maps")

print("U2")
cnt = 0
for trial in range(200):
    u = random.randint(1, 8); w = [random.randint(1, 9) for _ in range(u)]; W = sum(w)
    for k in range(u + 1):
        tot = Fr(0); num = 0
        for errs in itertools.combinations(range(u), k): tot += sum(w[i] for i in errs); num += 1
        assert tot / num == Fr(k, u) * W; cnt += 1
print(f"  {cnt} (weights, k) cases: the mean weighted error over all error sets of size k is exactly (k/u) * total weight")

print("U3")
g = 6; tol = Fr(3, 10); assigns = []
for u in range(1, 5):
    for pos in itertools.combinations(range(g), u):
        for lab in itertools.product(range(2), repeat=u):
            for w in itertools.product(range(1, 4), repeat=u): assigns.append((pos, lab, w))
def covered(lib):
    bad = 0
    for pos, lab, w in assigns:
        W = sum(w); ok = False
        for f in lib:
            err = sum(wi for p, b, wi in zip(pos, lab, w) if ((f >> p) & 1) != b)
            if err <= tol * W: ok = True; break
        bad += not ok
    return bad
line = []
for size in (8, 16, 32, 64):
    res = [covered([random.getrandbits(g) for _ in range(size)]) for _ in range(5)]; line.append(f"{size}: {min(res)}..{max(res)} uncovered")
full = covered(list(range(1 << g))); assert full == 0
print(f"  {len(assigns)} weighted assignments (at most 4 of 6 positions, weights 1..3), tolerance 0.3; random libraries of size " + "; ".join(line) + f"; all 64 functions: {full}")
worstp = min(Fr(sum(1 for f in range(1 << g) if sum(wi for p, b, wi in zip(pos, lab, w) if ((f >> p) & 1) != b) <= tol * sum(w)), 1 << g) for pos, lab, w in assigns)
print(f"  the hardest assignment is fit by a fraction {worstp} of all functions (single positions need an exact match: 1/2; the binomial estimate is a lower bound)")

print("U4")
for (delta, eps) in ((0.1, 0.1), (0.25, 0.05), (0.4, 0.2), (0.0625, 0.5)):
    R = 1 - H2(delta); best = None
    for i in range(1, 2000):
        eta = i / 20000
        if 2 * eta >= delta: break
        if (1 - eps) * (1 + eta) / (1 - eta) * (1 - H2(delta - 2 * eta)) / R < 1: best = eta
    f = (1 - eps) * (1 + best / 2) / (1 - best / 2) * (1 - H2(delta - best)) / R
    # the library term: P * (group size) * t^(1 - eta/2) ~ log^6(t) * t^(1 - eta/2) against t / log t  <=>  t^(eta/2) > log^7 t
    eta = best / 2; x = 10.0
    while x * eta / 2 < 7 * log2(x): x *= 1.5                     # x = log2 t
    print(f"  delta = {delta}, eps = {eps}: R = {R:.4f}; the constant is below 1 for eta up to about {best:.4f}; with eta = {eta:.4f} the size is {f:.4f} s (1 + o(1)); "
          f"the library term is below t/log t only for log2 t above about {x:.0f}")
t = 2.0 ** 40; eta = 0.01; delta = 0.1; l = floor((1 - eta) * 40 / (1 - H2(delta - 2 * eta))); Hh = 2 ** round(40 - 3 * log2(40)); P = ceil((1 + eta) * t / (Hh * l))
print(f"  sample count at t = 2^40, delta = 0.1, eta = 0.01: l = {l}, H = 2^{log2(Hh):.0f}, P = {P}; H*P = {Hh * P / (t / 40):.4f} t/log2 t against (1+eta)(1-H2(delta-2eta))/(1-eta) = {(1 + eta) * (1 - H2(delta - 2 * eta)) / (1 - eta):.4f} (the difference is the rounding of l and P)")

print("U5")
for m in (2 ** 10, 2 ** 20, 2 ** 40):
    r = ceil(log2(m)); r += (r % 2 == 0); print(f"  m = 2^{log2(m):.0f}: r = {r} (odd); 1/m + (7/8)^r = {1 / m + (7 / 8) ** r:.4f}")
print("  union bound: s log2 s + O(s) + n - (R - o(1)) (1 + eps) s log2 s / R = -(eps - o(1)) s log2 s")
