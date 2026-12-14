#!/usr/bin/env python3
"""Card cbee04c7c04a (self-contained; python3 -I flat.py).  The affine restriction step of the baseline.
F = GF(2^m), points (x, y) in F^2 (so n = 2m bits), output = k linearly independent bits Tr(a_j x y).
For an affine flat of dimension r let X be its projection to x and Y its vertical kernel (dim X + dim Y = r).
Claim on the card: for all but a 2^(k + m - r) fraction of the x in the projection, the k output bits are exactly
uniform on the fibre over x.  (Bad x: some nonzero combination a has Tr(a x y) = 0 on all of Y, i.e. a x lies in the
trace-dual of Y, a space of dimension m - dim Y; union over the 2^k - 1 combinations.)
Check: random flats for m = 4, 5, 6, all r, k = 1..3; exact uniformity tested on every fibre."""
import random
IRR = {4: 0b10011, 5: 0b100101, 6: 0b1000011}
rng = random.Random(11)
def mk(m):
    q = 1 << m
    def mul(x, y):
        z = 0
        while y:
            if y & 1: z ^= x
            y >>= 1; x <<= 1
            if x & q: x ^= IRR[m]
        return z
    T = [[mul(x, y) for y in range(q)] for x in range(q)]
    def tr(x):
        t = 0; y = x
        for _ in range(m): t ^= y; y = T[y][y]
        return t & 1
    TR = [tr(x) for x in range(q)]
    return q, T, TR
worst = -1e9; viol = 0; cases = 0
for m in (4, 5, 6):
    q, T, TR = mk(m)
    for _ in range(60 if m < 6 else 25):
        r = rng.randint(1, 2 * m); k = rng.randint(1, 3)
        a = [1 << j for j in range(k)]                      # independent field elements 1, alpha, alpha^2
        # random r-dimensional flat in F_2^(2m): points are ints with x = high m bits, y = low m bits
        basis = []
        while len(basis) < r:
            v = rng.randrange(1, 1 << (2 * m)); w = v
            for b in basis: w = min(w, w ^ b)
            if w: basis.append(w); basis.sort(reverse=True)
        off = rng.randrange(1 << (2 * m))
        pts = {off}
        for b in basis: pts |= {p ^ b for p in pts}
        fib = {}
        for p in pts: fib.setdefault(p >> m, []).append(p & (q - 1))
        bad = 0
        for x, ys in fib.items():
            cnt = {}
            for y in ys:
                z = T[x][y]; o = tuple(TR[T[aj][z]] for aj in a)
                cnt[o] = cnt.get(o, 0) + 1
            if len(cnt) != 2 ** k or len(set(cnt.values())) != 1: bad += 1
        frac = bad / len(fib); bound = 2.0 ** (k + m - r)
        cases += 1
        if frac > bound + 1e-12: viol += 1
        if bound < 1: worst = max(worst, frac / bound)
print(f"{cases} random flats (m = 4, 5, 6): violations of the 2^(k+m-r) bound: {viol}; "
      f"largest ratio bad-fraction / bound among nontrivial cases: {worst:.3f}")
