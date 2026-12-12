#!/usr/bin/env python3
"""Project 209 (post 20349175): exact checks of the dimension-loss bound 2h F(V) <= s (log2 s + C_h).

For spaces V of polynomial functions of degree <= r - h on r <= 8 bits (random polynomials, indicators of h-flats,
all polynomials of degree <= r - h, mixtures):
 L1  F(V) exactly over all 2^(r+1) affine forms; 2h F(V) <= s (log2 s + C_h), C_h = sum_{j<=h} 2^(-j/2).
 L2  for every affine cut m: U (kernel on the zero side) and W (image); for every second form l:
     loss_V(l) <= loss_U(l) + loss_W(l); hence F(V) <= F(U) + F(W) (sampled cuts, all l).
 L3  the averaging step: 2 E t <= s E H2(t/s) + s 2^(-h/2); and E (t/s - 1/2)_+ <= 2^(-h/2)/4.
 L4  the mean loss over nonconstant cuts is <= F(V); some nonconstant cut loses <= s (log2 s + 3)/(2h)."""
import itertools, random
from math import log2
random.seed(209)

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
def kernel_on(vs, mask):
    """A basis of {f in span(vs): f & mask == 0} (vs independent)."""
    # eliminate on the masked parts, tracking combinations
    rows = [(v & mask, v) for v in vs]; basis = {}; ker = []
    for m_, full in rows:
        while m_:
            hb = m_.bit_length() - 1
            if hb in basis: bm, bf = basis[hb]; m_ ^= bm; full ^= bf
            else: basis[hb] = (m_, full); break
        if not m_: ker.append(full)
    return ker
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
def all_polys(r, deg):
    out = []
    for m in range(1 << r):
        if bin(m).count("1") <= deg: out.append(sum(1 << x for x in range(1 << r) if x & m == m))
    return out

worst = 0.0; cnt = 0; sub_cnt = 0; worst_avg = 0.0; rows = []
for trial in range(260):
    r = random.choice((5, 6, 7, 8)); h = random.randint(1, r); kind = random.random()
    if kind < 0.35: gens = [truth_of_poly(r, r - h) for _ in range(random.randint(1, 14))]
    elif kind < 0.7: gens = [flat_indicator(r, h) for _ in range(random.randint(1, 14))]
    elif kind < 0.8 and r <= 7: gens = all_polys(r, r - h)
    else: gens = [truth_of_poly(r, r - h) for _ in range(4)] + [flat_indicator(r, h) for _ in range(6)]
    V = basis_of([g for g in gens if g]); s = len(V)
    if s == 0: continue
    full = (1 << (1 << r)) - 1
    forms = []
    for lin in range(1 << r):
        on = sum(1 << x for x in range(1 << r) if bin(x & lin).count("1") & 1)          # the set {l = 1} for constant 0
        forms.append((lin, 0, full ^ on)); forms.append((lin, 1, on))                    # (lin, const, zero-set mask)
    losses = [len(kernel_on(V, z)) for _, _, z in forms]
    F = sum(losses) / len(forms); Ch = sum(2 ** (-j / 2) for j in range(1, h + 1))
    assert 2 * h * F <= s * (log2(s) + Ch) + 1e-9
    ratio = 2 * h * F / (s * (log2(s) + Ch)); worst = max(worst, ratio); cnt += 1
    if ratio > 0.25: rows.append((ratio, r, h, s))
    # L3
    Et = F; EH = sum(H2(t / s) for t in losses) / len(forms); assert 2 * Et <= s * EH + s * 2 ** (-h / 2) + 1e-9
    plus = sum(max(t / s - 0.5, 0) for t in losses) / len(forms); assert plus <= 2 ** (-h / 2) / 4 + 1e-12
    worst_avg = max(worst_avg, plus / (2 ** (-h / 2) / 4))
    # L4
    nc = [t for (lin, c, z), t in zip(forms, losses) if lin]; assert sum(nc) / len(nc) <= F + 1e-12 and min(nc) <= s * (log2(s) + 3) / (2 * h) + 1e-9
    # L2 on a few first cuts
    if r <= 7 and s <= 20:
        for (lin, c, z0) in random.sample(forms, 6):
            z1 = full ^ z0; U = basis_of(kernel_on(V, z0)); Wsp = basis_of([v & z0 for v in V]); assert len(U) + len(Wsp) == s
            FU = FW = 0
            for (_, _, z), lv in zip(forms, losses):
                lu = len(kernel_on(U, z & z1)) if U else 0; lw = len(kernel_on(Wsp, z & z0)) if Wsp else 0
                assert lv <= lu + lw; FU += lu; FW += lw
            assert F <= (FU + FW) / len(forms) + 1e-12; sub_cnt += 1
rows.sort(reverse=True)
print(f"L1: {cnt} spaces, r = 5..8: 2h F(V) <= s (log2 s + C_h) in all; largest ratio {worst:.3f}; the closest cases (ratio, r, h, s): {[(round(a, 3), b, c, d_) for a, b, c, d_ in rows[:5]]}")
print(f"L2: {sub_cnt} (space, first cut) pairs: loss_V(l) <= loss_U(l) + loss_W(l) for every second form l, and F(V) <= F(U) + F(W)")
print(f"L3: 2 E t <= s E H2(t/s) + s 2^(-h/2) in all; E (t/s - 1/2)_+ is at most {worst_avg:.3f} of its bound 2^(-h/2)/4")
print("L4: the mean loss over nonconstant cuts is <= F(V), and some nonconstant cut loses <= s (log2 s + 3)/(2h), in all")
Cinf = sum(2 ** (-j / 2) for j in range(1, 200)); print(f"C_infinity = {Cinf:.4f} < 3")
for lg in (10, 20):
    n = 2 ** lg; d = lg + 2
    for c in (1, 4, 16):
        s_log = 4 * n; h = c * n * lg; q = d * (s_log + 3) / (2 * (h - d + 1)); ok = s_log + n * log2(q) < 0 if q > 0 else True
        print(f"  n = 2^{lg}, s = 2^(4n), h = {c} n log2 n: q = {q:.3f}; s q^k < 1: {ok}")
