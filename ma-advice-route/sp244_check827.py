# Independent check of 20353827: enumerate per-triple factor types directly from the 8 triples.
from fractions import Fraction
from itertools import product
w = {0: Fraction(0), 1: Fraction(7, 20), 2: Fraction(1), 3: Fraction(3, 4)}
# per triple: factor z + t*q as a polynomial over GF(2) in t, represented as (c0, c1)
types = {}
for x, y, z in product((0, 1), repeat=3):
    q = (x*y + x*z + y*z + z) % 2
    key = (z, q)
    types.setdefault(key, []).append(w[x+y+z])
print({k: (len(v), sum(v)) for k, v in types.items()})
avg_unused = sum(w[a+b+c] for a, b, c in product((0, 1), repeat=3)) / 8
def run(k, j):
    # DP over GF(2)[t]/(t^(j+1)): state = polynomial (tuple of bits), track count and weight sum (as product)
    from collections import defaultdict
    st = {tuple([1] + [0]*j): (1, Fraction(1))}
    for _ in range(k):
        nst = defaultdict(lambda: [0, Fraction(0)])
        for poly, (cnt, ws) in st.items():
            for (c0, c1), wl in types.items():
                # multiply poly by (c0 + c1 t) mod t^(j+1)
                newp = [0]*(j+1)
                for a, b in enumerate(poly):
                    if b:
                        if c0: newp[a] ^= 1
                        if c1 and a+1 <= j: newp[a+1] ^= 1
                newp = tuple(newp)
                for wt in wl:
                    nst[newp][0] += cnt
                    nst[newp][1] += ws * wt
        st = {p: tuple(v) for p, v in nst.items()}
    # P = sum of coefficients a=0..j, i.e. evaluate poly at t=1 truncated: parity of all coefficients
    n = s = 0
    for poly, (cnt, ws) in st.items():
        if sum(poly) % 2:
            n += cnt; s += ws
    mean = s / n * avg_unused**j
    return n, mean
for k, j in [(11, 7), (18, 12)]:
    n, mean = run(k, j)
    print(k, j, n, mean, mean > Fraction(171, 220)**(k+j), float(mean)**(1/(k+j)), float(Fraction(171,220)))
