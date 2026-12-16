"""usage: gp_orbits.py ORBIT_OUTPUT N.  Which orbit reps of U (orbitnN output) are scalings/Frobenius images of a
geometric-progression span <1, b, ..., b^(m-1)> (b of degree n)?  Key = min over the
K* x Gal orbit members containing 1 of the sorted tuple of elements."""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import IRRED, mul, inv, power

n = int(sys.argv[2]) if len(sys.argv) > 2 else 8
poly = IRRED[n]
m = n // 2


def span(vs):
    s = {0}
    for v in vs:
        if v not in s:
            s |= {x ^ v for x in s}
    return s


def key(S):
    best = None
    for u in S:
        if u == 0:
            continue
        ui = inv(u, n, poly)
        T = {mul(ui, x, n, poly) for x in S}
        for i in range(n):
            t = tuple(sorted(T))
            if best is None or t < best:
                best = t
            T = {mul(x, x, n, poly) for x in T}
    return best


gp = {}
for b in range(2, 1 << n):
    if any(power(b, 1 << k, n, poly) == b for k in range(1, n) if n % k == 0):
        continue  # b in a proper subfield
    k = key(span([power(b, i, n, poly) for i in range(m)]))
    gp.setdefault(k, []).append(b)
print("GP orbits:", len(gp), "sizes", sorted(len(v) for v in gp.values()))
fname = sys.argv[1]
for line in open(fname):
    if "best=" not in line:
        continue
    best = int(re.search(r"best=(\d+)", line).group(1))
    U = [int(x) for x in re.search(r"fam: <([^>]*)>", line).group(1).split(",")]
    k = key(span(U))
    print(line.split()[1], "best", best, "GP-orbit" if k in gp else "not GP")
