"""S1 checks of the evaluator on the planner's examples F3, F4 and type-I normal bases."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import IRRED, is_irreducible, mul, power, patterns, independent, classes


def popc(x):
    return bin(x).count("1")


def elem_of_order(N, n, poly):
    q = (1 << n) - 1
    assert q % N == 0
    for g in range(2, 1 << n):
        z = power(g, q // N, n, poly)
        if all(power(z, N // p, n, poly) != 1 for p in range(2, N + 1) if N % p == 0 and all(p % r for r in range(2, p))):
            return z
    raise ValueError


def subfield_elems(k, n, poly):
    """Elements of GF(2^k) inside GF(2^n): x with x^(2^k) = x."""
    return [x for x in range(1 << n) if power(x, 1 << k, n, poly) == x]


for n, p in IRRED.items():
    assert is_irreducible(p, n), n

for n in (4, 6, 8, 10):
    poly = IRRED[n]
    m = n // 2
    # F3: polynomial basis a^j, a = x
    B = [power(2, j, n, poly) for j in range(n)]
    pats = patterns(B, range(m), n, poly)
    print(f"F3 n={n}: polynomial basis, I={{0..m-1}}: P={len(pats)} (m+1={m+1})",
          sorted(sorted(i for i in range(n) if J >> i & 1) for J in pats)[:12])
    # F4: L = GF(2^m), B = L-basis * {1, w}, U = L
    L = subfield_elems(m, n, poly)
    # F2-basis of L
    Lb = []
    for x in L:
        if x and independent(Lb + [x]):
            Lb.append(x)
        if len(Lb) == m:
            break
    w = next(x for x in range(2, 1 << n) if x not in L)
    B = Lb + [mul(l, w, n, poly) for l in Lb]
    assert independent(B)
    pats = patterns(B, range(m), n, poly)
    print(f"F4 n={n}: U = L (subfield of dim m), B = L-basis x {{1,w}}: P={len(pats)}")

for n in (4, 10, 12):
    poly = IRRED[n]
    m = n // 2
    z = elem_of_order(n + 1, n, poly)
    B = [power(z, j, n, poly) for j in range(1, n + 1)]
    assert independent(B)
    pats = patterns(B, range(m), n, poly)
    print(f"type-I normal n={n}: I = first m powers: P={len(pats)} (n+1-m={n+1-m})")

# class structure check for n=4 polynomial basis
n = 4
poly = IRRED[n]
B = [power(2, j, n, poly) for j in range(n)]
cl = classes(B, n, poly)
print("n=4 polynomial basis classes sizes:", sorted(len(c) for c in cl))
