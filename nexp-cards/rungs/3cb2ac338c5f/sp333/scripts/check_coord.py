"""Validate orbit8's adapted-basis test (mode fam) for n = 8.

Positives: families of coordinate subspaces (any dims) of random bases must give 1
(a false 0 would make orbit8 under-count).  Negatives: families containing two
subspaces A, B together with a third C such that dim(A n (B + C)) differs from
dim(A n B) + dim(A n C) - dim(A n B n C) (not distributive) must give 0.
Also: classes computed by gf.py for random bases must give 1.
"""
import sys, os, random, subprocess, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import IRRED, independent, classes

here = os.path.dirname(os.path.abspath(__file__))
n = 8
rng = random.Random(7)


def span(vs):
    s = {0}
    for v in vs:
        if v not in s:
            s |= {x ^ v for x in s}
    return s


def basis_of(S):
    b = []
    cur = {0}
    for x in sorted(S):
        if x not in cur:
            b.append(x)
            cur = span(b)
    return b


lines, expect = [], []
for t in range(300):
    while True:
        B = [rng.randrange(1, 256) for _ in range(n)]
        if independent(B):
            break
    k = rng.randrange(2, 14)
    fam = []
    for _ in range(k):
        J = [j for j in range(n) if rng.random() < 0.5] or [0]
        fam.append([B[j] for j in J])
    lines.append(f"{k} " + " ".join(f"{len(f)} " + " ".join(map(str, f)) for f in fam))
    expect.append(1)
# classes of random bases (all 4-subsets in one class)
for t in range(40):
    while True:
        B = [rng.randrange(1, 256) for _ in range(n)]
        if independent(B):
            break
    cl = max(classes(B, n, IRRED[n]), key=len)
    fam = [[B[j] for j in range(n) if J >> j & 1] for J in cl]
    lines.append(f"{len(fam)} " + " ".join(f"4 " + " ".join(map(str, f)) for f in fam))
    expect.append(1)
# non-distributive triples
neg = 0
while neg < 200:
    A, Bs, C = (span([rng.randrange(1, 256) for _ in range(rng.randrange(1, 6))]) for _ in range(3))
    BC = span(list(Bs | C))
    lhs = len(A & BC)
    rhs_dim = (len(A & Bs).bit_length() - 1) + (len(A & C).bit_length() - 1) - (len(A & Bs & C).bit_length() - 1)
    if lhs.bit_length() - 1 != rhs_dim:
        fam = [basis_of(A), basis_of(Bs), basis_of(C)]
        lines.append("3 " + " ".join(f"{len(f)} " + " ".join(map(str, f)) for f in fam))
        expect.append(0)
        neg += 1
out = subprocess.run([os.path.join(here, "orbit8"), "fam"], input="\n".join(lines) + "\n",
                     capture_output=True, text=True).stdout.split()
got = list(map(int, out))
assert len(got) == len(expect)
bad = [i for i, (g, e) in enumerate(zip(got, expect)) if g != e]
print(f"families tested: {len(expect)} ({expect.count(1)} coordinatizable, {expect.count(0)} non-distributive); mismatches: {len(bad)}")
