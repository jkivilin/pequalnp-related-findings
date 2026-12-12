#!/usr/bin/env python3
"""Exact checks for project 138 (field-valued controls).

F1.  Corner identity.  For r controls in GF(Q) and every pair of control arrays (u0, u1) of
     one block: XOR over the 2^r corners of pi(prod_j u_j^(eps_j)) = pi(prod_j (u0_j + u1_j)).
     Exhaustive for (r, Q) = (1, 2), (2, 4), (3, 8): 4 + 256 + 262,144 pairs; all nonzero
     linear functionals pi.
F2.  Survival probability: the exact fraction of pairs with pi(prod (u0_j + u1_j)) = 1 equals
     rho = (1 - 1/Q)^r * Q / (2(Q - 1)), and rho >= 1/4 whenever Q >= 2r (table for r <= 64).
F3.  Monomials: among the control bits and data bits of the blocks, a multilinear monomial of
     degree <= r that contains a bit of every control column contains no data bit (counting);
     and for (r, Q) = (2, 4) with one block and 1 data bit, every polynomial of degree <= 2 over
     F_3 has a ternary corner product independent of the data bit (random sample)."""
import itertools, random
from fractions import Fraction as Fr
IRR = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011}
def mk(q):
    def mul(a, b):
        r = 0
        for i in range(q):
            if (b >> i) & 1: r ^= a << i
        for i in range(2 * q - 2, q - 1, -1):
            if (r >> i) & 1: r ^= IRR[q] << (i - q)
        return r
    return mul
par = lambda v: bin(v).count("1") & 1

print("F1 / F2")
total = 0
for r, q in ((1, 1), (2, 2), (3, 3)):
    Q = 1 << q; mul = mk(q); pairs = 0; live = {pi: 0 for pi in range(1, Q)}
    for u0 in itertools.product(range(Q), repeat=r):
        for u1 in itertools.product(range(Q), repeat=r):
            acc = 0                                     # field sum over corners of the product
            for eps in itertools.product((0, 1), repeat=r):
                p = 1
                for j in range(r): p = mul(p, u1[j] if eps[j] else u0[j])
                acc ^= p
            d = 1
            for j in range(r): d = mul(d, u0[j] ^ u1[j])
            assert acc == d                              # so pi(acc) = pi(d) for every linear pi
            for pi in live: live[pi] += par(d & pi)
            pairs += 1
    rho = (1 - Fr(1, Q)) ** r * Fr(Q, 2 * (Q - 1))
    assert all(Fr(v, pairs) == rho for v in live.values())
    total += pairs
    print(f"  r = {r}, Q = {Q}: {pairs} pairs: the sum over corners of the product equals prod (u0 + u1) in the field "
          f"(hence for every linear pi); live fraction = {rho} = {float(rho):.4f} for all {Q - 1} functionals")
print(f"  total pairs checked: {total}")
worst = min(((1 - Fr(1, Q)) ** r * Fr(Q, 2 * (Q - 1)), r, Q) for r in range(1, 65) for Q in (2 ** e for e in range(1, 10)) if 2 * r <= Q < 4 * r or (r == 1 and Q == 2))
print(f"  rho over 1 <= r <= 64 with 2r <= Q < 4r, Q a power of two: least value {float(worst[0]):.4f} at r = {worst[1]}, Q = {worst[2]} (claim >= 1/4)")
assert worst[0] >= Fr(1, 4)

print("F3")
random.seed(1)
r, q = 2, 2; Q = 4; mul = mk(q)
nb = r * q + 1                                           # control bits of one block, then one data bit
cols = [list(range(j * q, (j + 1) * q)) for j in range(r)]
mons = [m for d in range(r + 1) for m in itertools.combinations(range(nb), d)]
meets_all = [m for m in mons if all(any(v in c for v in m) for c in cols)]
assert all(nb - 1 not in m for m in meets_all)
print(f"  r = {r}, Q = {Q}: {len(meets_all)} monomials of degree <= {r} meet both columns; none contains the data bit")
for trial in range(300):
    R = {m: random.randrange(1, 3) for m in mons if random.random() < 0.6}
    def ev(x): return sum(c for m, c in R.items() if all(x[v] for v in m)) % 3
    for u0 in range(1 << (r * q)):
        for u1 in range(1 << (r * q)):
            vals = []
            for y in (0, 1):
                e = 0
                for eps in itertools.product((0, 1), repeat=r):
                    x = [0] * nb
                    for j in range(r):
                        src = u1 if eps[j] else u0
                        for v in cols[j]: x[v] = (src >> v) & 1
                    x[nb - 1] = y
                    e += (1 if sum(eps) % 2 == 0 else -1) * ev(x)
                vals.append(e % 3)
            assert vals[0] == vals[1]
print("  300 random ternary polynomials of degree <= 2: the corner product never depends on the data bit")
