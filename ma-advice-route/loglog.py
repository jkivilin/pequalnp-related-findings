#!/usr/bin/env python3
"""Project 215 (post 20350093): exact and numeric checks of the log-log gain and of the one-flat example.

G1  The refined bound T_h F(V) <= s (log2 s + (1/2) sum_j L_j 2^(-j/2)) with budget B = log2 s, exactly over all affine cuts,
    for spaces on 5..8 bits; and the steps: f <= u_h; E y >= f - 2^(-h/2)/2; H(y) >= L_h min(y, u_h).
G2  The example (all polynomials of degree <= b on an m-dimensional coordinate flat, extended by zero), r = 8:
    rank on every affine flat of codimension d (all hyperplanes; sampled codimension 2 and 3) against sum_{i<=b} C(m-d, i).
    The rank is C(m - d', <= b) where d' is the codimension of the intersection inside the flat.
G3  Numbers: T_h against C n d; retention against e^(-A/C); the union threshold C(A); the error constant."""
import itertools, random
from math import log2, comb, exp, log, ceil
random.seed(215)

def rank(vs):
    basis = {}; r_ = 0
    for v in vs:
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; r_ += 1; break
    return r_
def basis_of(vs):
    basis = {}; out = []
    for v0 in vs:
        v = v0
        while v:
            hb = v.bit_length() - 1
            if hb in basis: v ^= basis[hb]
            else: basis[hb] = v; out.append(v0); break
    return out
def H2(x): return 0.0 if x <= 0 or x >= 1 else -x * log2(x) - (1 - x) * log2(1 - x)
def truth_of_poly(r, deg):
    tab = [0] * (1 << r)
    for m in range(1 << r):
        if bin(m).count("1") <= deg and random.random() < 0.5: tab[m] = 1
    for i in range(r):
        for x in range(1 << r):
            if (x >> i) & 1: tab[x] ^= tab[x ^ (1 << i)]
    return sum(b << x for x, b in enumerate(tab))
def flat_indicator(r, h):
    while True:
        vecs = [random.randrange(1, 1 << r) for _ in range(h)]
        if rank(vecs) == h: break
    base = random.randrange(1 << r); v = 0
    for bits in range(1 << h):
        x = base
        for i in range(h):
            if (bits >> i) & 1: x ^= vecs[i]
        v |= 1 << x
    return v
def all_polys(r, deg): return [sum(1 << x for x in range(1 << r) if x & m == m) for m in range(1 << r) if bin(m).count("1") <= deg]
def zero_masks(r):
    full = (1 << (1 << r)) - 1; out = []
    for lin in range(1 << r):
        on = sum(1 << x for x in range(1 << r) if bin(x & lin).count("1") & 1)
        out.append((lin, 0, full ^ on)); out.append((lin, 1, on))
    return out

print("G1")
cnt = 0; worst = 0.0; gain = []
for trial in range(200):
    r = random.choice((5, 6, 7, 8)); h = random.randint(1, r); kind = random.random()
    if kind < 0.35: gens = [truth_of_poly(r, r - h) for _ in range(random.randint(1, 14))]
    elif kind < 0.7: gens = [flat_indicator(r, h) for _ in range(random.randint(1, 14))]
    elif kind < 0.85 and r <= 7: gens = all_polys(r, r - h)
    else: gens = [truth_of_poly(r, r - h) for _ in range(4)] + [flat_indicator(r, h) for _ in range(6)]
    V = basis_of([g for g in gens if g]); s = len(V)
    if s == 0: continue
    forms = zero_masks(r); losses = [s - rank([v & z for v in V]) for _, _, z in forms]; F = sum(losses) / len(forms); f = F / s
    B = log2(s); u = [None] + [min(0.5, (B + 3) / (2 * j)) for j in range(1, h + 1)]; L = [None] + [log2(1 / u[j]) for j in range(1, h + 1)]
    T = sum(L[1:]); E = 0.5 * sum(L[j] * 2 ** (-j / 2) for j in range(1, h + 1))
    assert T * F <= s * (log2(s) + E) + 1e-9 and f <= u[h] + 1e-12
    ys = [min(t / s, 1 - t / s) for t in losses]; assert sum(ys) / len(ys) >= f - 2 ** (-h / 2) / 2 - 1e-12
    assert all(H2(y) >= L[h] * min(y, u[h]) - 1e-12 for y in ys)
    worst = max(worst, T * F / (s * (log2(s) + E))); cnt += 1; gain.append(T / (2 * h))
print(f"  {cnt} spaces: T_h F(V) <= s (log2 s + E_h) with B = log2 s (largest ratio {worst:.3f}); f <= u_h; mean of y >= f - 2^(-h/2)/2; H(y) >= L_h min(y, u_h) for every cut")
print(f"  error constant (1/2) sum_j (1 + log2 j) 2^(-j/2) = {0.5 * sum((1 + log2(j)) * 2 ** (-j / 2) for j in range(1, 400)):.3f}")

print("G2")
r, m, b = 8, 5, 2
V = [sum(1 << x for x in range(1 << r) if (x >> m) == 0 and x & mk == mk) for mk in range(1 << m) if bin(mk).count("1") <= b]; s = len(V); assert s == sum(comb(m, i) for i in range(b + 1))
def flat_mask(eqs):
    return sum(1 << x for x in range(1 << r) if all((bin(x & e).count("1") & 1) == c for e, c in eqs))
for d in (1, 2, 3):
    claim = sum(comb(m - d, i) for i in range(b + 1)); hist = {}
    if d == 1: sysl = [[(e, c)] for e in range(1, 1 << r) for c in (0, 1)]
    else:
        sysl = []
        while len(sysl) < 1500:
            es = [random.randrange(1, 1 << r) for _ in range(d)]
            if rank(list(es)) == d: sysl.append([(e, random.randint(0, 1)) for e in es])
        # add structured systems: equations among the fixed coordinates (flats containing the support)
        sysl.append([(1 << (m + i), 0) for i in range(d)])
    for eqs in sysl:
        fm = flat_mask(eqs); rk = rank([v & fm for v in V])
        # codimension of the intersection inside the flat: rank of the equations restricted to the free coordinates, if consistent
        lowmask = (1 << m) - 1; pts = [x for x in range(1 << m) if all((bin(x & e).count("1") & 1) == c for e, c in eqs)]
        if pts:
            dprime = m - (len(pts).bit_length() - 1); assert rk == sum(comb(m - dprime, i) for i in range(b + 1))
        else: assert rk == 0
        hist[rk] = hist.get(rk, 0) + 1
    over = sum(c for k_, c in hist.items() if k_ > claim)
    print(f"  d = {d}: s = {s}; claimed maximum sum_(i<=b) C(m-d, i) = {claim}; ranks found {dict(sorted(hist.items()))}; flats above the claimed maximum: {over} of {len(sysl)} (a flat containing the support keeps rank {s})")

print("G3")
def T_of(h, B): return sum(log2(1 / min(0.5, (B + 3) / (2 * j))) for j in range(1, int(h) + 1))
for lg in (10, 14, 18):
    n = 2 ** lg; d = lg + 2
    for A, C in ((1, 2), (1, 4), (2, 8)):
        B = A * n; h = int(C * n * d / log2(d)); T = T_of(h - d + 1, B); ret = (1 - (B + 2.5) / T) ** d
        print(f"  n = 2^{lg}, A = {A}, C = {C}: h = {h / (n * lg):.2f} n log2 n; T_(h-d+1)/(C n d) = {T / (C * n * d):.3f}; retention bound (1 - (B+c)/T)^d = {ret:.4f} (limit e^(-A/C) = {exp(-A / C):.4f}); 209's T = 2h gives {max(0.0, 1 - d * (B + 3) / (2 * (h - d + 1))):.4f}")
for A in (0.5, 1, 2, 4):
    print(f"  union threshold: A = {A}: C > A/(-ln(1 - 2^-A)) = {A / -log(1 - 2 ** -A):.2f}   [209 needed h > A 2^(A-1) n d, i.e. no 1/log2 d factor]")
