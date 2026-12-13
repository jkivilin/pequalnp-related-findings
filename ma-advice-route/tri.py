#!/usr/bin/env python3
"""Project 237, item 9 (post 20352408): triangular masking for fixed degree d, implemented for d = 2, 3 (self-contained).

Variables x_1..x_n are bits 0..n-1 (bit k = x_{k+1}).  P is a random binary polynomial of degree d.
 R1  Regrouping: P = sum over nonempty groups (i, r), r < d, of x_i..x_{i-r+1} (x_{i-r} + B_ir(lower bits))
                   + pooled consecutive d-runs + remainder of degree <= d-1, exactly (truth tables).
 R2  Groups (r, i mod (r+1)) and (d-runs, i mod d): blocks are disjoint, and under uniform input the integer T_g is
     EXACTLY binomial (N_g, 2^(-b)): the full histogram is compared with C(N,k) (2^b - 1)^(N-k) 2^(n - bN).
 R3  With the interpolant of (-1)^T on a window per group: A = (-1)^remainder prod_g interp_g(T_g) equals (-1)^P at every
     point that is not exceptional in any group.
 R4  Exception generation: for every group the list built from (active blocks, non-all-one strings, free bits) and the
     inverse triangular map equals the brute-force exceptional set; the union with "first exceptional group" has no
     duplicates; corrections (-1)^P(x) - A(x) at those points make the sum exact.
 R5  d = 2: the number of Walsh characters of A against the bound prod_g sum_{j <= D_g} C(N_g, j) 3^j, and the total.
 R6  The exponent bound g [H2(2 eta) + 2 d eta] for d = 2, 3 and the resulting epsilon_d (arithmetic only)."""
import itertools, random
from math import comb, log2, ceil, floor, exp, log
import numpy as np
random.seed(2379); np.random.seed(2379)
def fwht(a):
    a = a.astype(np.float64).copy(); h = 1; n = len(a)
    while h < n:
        a = a.reshape(-1, 2, h); a = np.concatenate([a[:, 0, :] + a[:, 1, :], a[:, 0, :] - a[:, 1, :]], axis=1).reshape(-1); h *= 2
    return a
def interp_vals(T, l, h):
    out = np.zeros(len(T)); cache = {}
    for idx, t in enumerate(T.tolist()):
        if t not in cache:
            s = 0; c = 1
            for j in range(h - l + 1): s += (-2) ** j * c; c = c * (t - l - j) // (j + 1)
            cache[t] = (-1) ** l * s
        out[idx] = cache[t]
    return out
def run_case(n, d, cw, dens):
    N = 1 << n; xs = np.arange(N); ev = lambda mask: ((xs & mask) == mask).astype(np.int64)
    top = {sum(1 << k for k in c) for c in itertools.combinations(range(n), d) if random.random() < dens}; lower = set()
    for dd in range(d):
        for c in itertools.combinations(range(n), dd):
            if random.random() < 0.3: lower ^= {sum(1 << k for k in c)}
    Ptab = np.zeros(N, dtype=np.int64)
    for m in top | lower: Ptab ^= ev(m)
    groups = {}; runs = set()
    for m in top:
        i = m.bit_length() - 1; r = 0
        while r < d and (m >> (i - r)) & 1: r += 1
        if r == d: runs ^= {m}
        else: groups.setdefault((i, r), set()).add(m & ~sum(1 << (i - k) for k in range(r)))
    rem = set(lower)
    for (i, r) in groups:
        back = sum(1 << (i - k) for k in range(r + 1))
        if r + 1 == d: runs ^= {back}
        else: rem ^= {back}
    def Btab(rest):
        t = np.zeros(N, dtype=np.int64)
        for mm in rest: t ^= ev(mm)
        return t
    termval = {}
    for (i, r), rest in groups.items():
        assert all(mm < (1 << (i - r)) for mm in rest) and i - r >= 0
        termval[(i, r)] = ev(sum(1 << (i - k) for k in range(r))) * (((xs >> (i - r)) & 1) ^ Btab(rest))
    remtab = Btab(rem); recon = remtab.copy()
    for v in termval.values(): recon ^= v
    for m in runs: recon ^= ev(m)
    assert (recon == Ptab).all()                                                    # R1
    G = {}
    for (i, r) in groups: G.setdefault(("mod", r, i % (r + 1)), []).append((i, r))
    for m in runs: i = m.bit_length() - 1; G.setdefault(("run", d, i % d), []).append((i, d - 1))
    A = (1 - 2 * remtab).astype(np.float64); exc_any = np.zeros(N, dtype=bool); bound = 1; first_exc = np.full(N, -1); gen_ok = True; glist = sorted(G)
    for gi, key in enumerate(glist):
        blocks = sorted(G[key]); b = key[1] + 1 if key[0] == "mod" else d; Ng = len(blocks)
        used = 0
        for (i, r) in blocks:
            mask = sum(1 << (i - k) for k in range(b)); assert used & mask == 0; used |= mask                # disjoint blocks
        T = np.zeros(N, dtype=np.int64)
        for (i, r) in blocks: T += termval[(i, r)] if key[0] == "mod" else ev(sum(1 << (i - k) for k in range(d)))
        hist = np.bincount(T, minlength=Ng + 1); assert all(int(hist[k]) == comb(Ng, k) * (2 ** b - 1) ** (Ng - k) * 2 ** (n - b * Ng) for k in range(Ng + 1))   # R2
        mean = Ng / 2 ** b; l = max(0, ceil(mean - cw)); h = min(Ng, floor(mean + cw)); 
        if l > h: l = h = 0
        A *= interp_vals(T, l, h); exc = (T < l) | (T > h); bound *= sum(comb(Ng, j) * 3 ** j for j in range(h - l + 1))
        # R4: generate the exceptions of this group in the transformed coordinates and invert the triangular map
        gen = set(); free = [k for k in range(n) if not (used >> k) & 1]
        for cnt in [c for c in range(Ng + 1) if c < l or c > h]:
            for act in itertools.combinations(range(Ng), cnt):
                choices = []
                for bi, (i, r) in enumerate(blocks):
                    pos = [i - k for k in range(b)]; choices.append([sum(1 << p for p in pos)] if bi in act else [sum(1 << p for p, bit in zip(pos, bits) if bit) for bits in itertools.product((0, 1), repeat=b) if not all(bits)])
                for combo in itertools.product(*choices):
                    base = sum(combo)
                    for fb in range(1 << len(free)):
                        xp = base | sum(1 << free[t] for t in range(len(free)) if (fb >> t) & 1); x = xp
                        if key[0] == "mod":
                            for (i, r) in blocks:                                   # increasing i: lower bits are already final
                                low = x & ((1 << (i - r)) - 1); x ^= (sum(1 for mm in groups[(i, r)] if low & mm == mm) & 1) << (i - r)
                        gen.add(x)
        gen_ok &= gen == set(np.nonzero(exc)[0].tolist())
        newly = exc & ~exc_any; first_exc[newly] = gi; exc_any |= exc
    F = 1 - 2 * Ptab; good = ~exc_any; assert np.allclose(A[good], F[good])                                   # R3
    corr = np.where(exc_any, F - A, 0.0); assert np.allclose(A + corr, F) and gen_ok and (first_exc[exc_any] >= 0).all()
    nchar = int((np.abs(fwht(A) / N) > 1e-9).sum()) if d == 2 else None
    return len(glist), int(exc_any.sum()), nchar, bound
for (n, d) in ((10, 2), (12, 2), (14, 2), (10, 3), (12, 3)):
    for cw in (1, 2):
        g, nexc, nchar, bound = run_case(n, d, cw, 0.5)
        extra = f"; Walsh characters of A: {nchar} (bound {bound}); total {nchar + nexc} of 2^n = {1 << n}" if d == 2 else "; A is a combination of signs of degree <= 2 (not expanded here)"
        print(f"n = {n}, d = {d}, window half-width {cw}: {g} groups; R1 regrouping exact; R2 every T_g exactly binomial; R3 A = (-1)^P off the exceptions; R4 generated exception lists = brute force; exceptional points {nexc}{extra}")
H2 = lambda p: -p * log2(p) - (1 - p) * log2(1 - p)
print("R6:")
eps_prev = None
for d in (2, 3, 4):
    g = sum(r + 1 for r in range(1, d)) + d
    if d == 2:
        # degree-1 signs are characters: no recursion; cost = terms + exceptions
        best = max(((min(1 - g * (H2(2 * eta) + 2 * d * eta), 2 * eta * eta / log(2))), eta) for eta in [k / 10000 for k in range(1, 400)]); eps = best[0]
    else:
        target = eps_prev / 2; lo_, hi_ = 1e-300, 0.2
        for _ in range(2000):
            mid = (lo_ * hi_) ** 0.5
            if g * (H2(2 * mid) + 2 * d * mid) < target: lo_ = mid
            else: hi_ = mid
        eta = lo_; eps = min(eps_prev / 2, 2 * eta * eta / log(2)); best = (eps, eta)
    print(f"  d = {d}: g = {g} groups; eta = {best[1]:.3e}; epsilon_d >= {eps:.3e} (exceptions 2 exp(-2 eta^2 n) = 2^(-{2 * best[1] ** 2 / log(2):.3e} n) per group)"); eps_prev = eps
