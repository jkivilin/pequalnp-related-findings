"""Check the squarefree family of the lower-bound theorem for larger n (no full scan).

n = 2tk + r, f irreducible of degree n, alpha = x mod f, q_1..q_2t distinct monic
irreducibles of degree k, B = {alpha^i : i < r} u {alpha^i / q_s(alpha) : s <= 2t, i < k},
I = polynomial-block indices i < r/2 plus blocks S0 = {1..t}.  For every t-subset S,
d_S = q_S(alpha)/q_S0(alpha) must satisfy J(d_S) = J_S exactly (computed from coordinates).
usage: python3 -I verify_family.py k t r
"""
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import mul, inv, power, Basis, is_irreducible
from construct import irreducibles

k, t, r = map(int, sys.argv[1:4])
n = 2 * t * k + r
assert r % 2 == 0 and n % 2 == 0
m = n // 2
rng = random.Random(n)
while True:
    f = (1 << n) | rng.getrandbits(n) | 1
    if is_irreducible(f, n):
        break
qs = irreducibles(k)[:2 * t]
assert len(qs) == 2 * t, "not enough irreducibles of degree k"
B, blk = [], []
for i in range(r):
    B.append(power(2, i, n, f))
for s, q in enumerate(qs):
    qi = inv(q, n, f)  # q(alpha) = q itself (deg q < n)
    blk.append(list(range(len(B), len(B) + k)))
    for i in range(k):
        B.append(mul(power(2, i, n, f), qi, n, f))
bas = Basis(B, n)  # raises if dependent
poly_half = list(range(r // 2))


def qprod(S):
    p = 1
    for s in S:
        p = mul(p, qs[s], n, f)
    return p


S0 = tuple(range(t))
I = set(poly_half) | {j for s in S0 for j in blk[s]}
Imask = sum(1 << j for j in I)
assert len(I) == m
cnt = 0
for S in itertools.combinations(range(2 * t), t):
    d = mul(qprod(S), inv(qprod(S0), n, f), n, f)
    J = {j for j in range(n) if bas.coords(mul(d, B[j], n, f)) & ~Imask == 0}
    JS = set(poly_half) | {j for s in S for j in blk[s]}
    assert J == JS, (S, sorted(J), sorted(JS))
    cnt += 1
print(f"n={n} (k={k}, t={t}, r={r}), f={hex(f)}: basis independent; {cnt} = C({2*t},{t}) distinct "
      f"patterns J(d) of size m={m} verified")
