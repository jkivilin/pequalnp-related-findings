#!/usr/bin/env python3
"""Project 256 (b): an exact identity that bounds the reachable shifts (self-contained; the domain is copied from
project 94's caseb_domain.py).

For a side-0 address x write [S] for the indicator "x has all coordinates of S set".  With the free pair {8, 9}:
    2 [type e_1][8,9] + 3 [type v_2][8,9]  =  2 [1,8,9] + [2,8,9] - [3,8,9] - [4,8,9] + [6,8,9]      on every side-0 address.
The right side is a combination of side-0 moments of degree 3, and those vanish for the difference of two tables with
equal moments of degree <= 4 (the side-1 part of a moment S is the moment of S with the selector, of degree <= 4).
Hence for any table y with the planted moments:  2 c(e_1) + 3 * shift = 0,  where shift = change of the row count and
c(e_1) = change of the count on the e_1 addresses with bits 8, 9 set.  A 0/1 table can change that count by at most
(number of planted ones) downwards and (number of planted zeros) upwards, which bounds |shift|."""
import itertools
L = 7; T = 4; K = 2 * L + 3; H = [2 * L + 1, 2 * L + 2]; h = (L + 1) // 2
TYPE = {0: list(range(1, L + 1)), 1: list(range(L + 1, 2 * L + 1))}
BLOCKS = {0: [TYPE[1][:h] + [H[0]], TYPE[1][h:] + [H[1]]], 1: [TYPE[0][:h] + [H[0]], TYPE[0][h:] + [H[1]]]}
def e(i): return tuple(1 if q == i else 0 for q in range(1, L + 1))
def add(*vs): return tuple(sum(x) for x in zip(*vs))
G = [tuple([0] * L), e(L), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, L + 1)]
E1 = e(1)
def addresses():
    out = []
    for side in (0, 1):
        free = [c for b in BLOCKS[side] for c in b]
        for z in G + [E1]:
            for bits in itertools.product((0, 1), repeat=len(free)):
                y = dict(zip(free, bits))
                if z == E1 and any(all(y[c] for c in b) for b in BLOCKS[side]): continue
                x = [0] * K; x[0] = side
                for lab in range(1, L + 1): x[TYPE[side][lab - 1]] = z[lab - 1]
                for c, v in y.items(): x[c] = v
                out.append((tuple(x), side, z))
    return out
def monos(x):
    ones = [c for c in range(K) if x[c]]
    for dd in range(T + 1):
        for S in itertools.combinations(ones, dd): yield S

Y = addresses(); ok = True; n0 = 0
v2 = add(e(2), e(1)); zeros = ones = 0
for x, s, z in Y:
    if s != 0: continue
    n0 += 1; f = x[8] and x[9]
    lhs = 2 * int(z == E1 and f) + 3 * int(z == v2 and f)
    rhs = int(f) * (2 * x[1] + x[2] - x[3] - x[4] + x[6])
    ok &= lhs == rhs
    if z == E1 and f:
        b = sum(x[c] for bl in BLOCKS[0] for c in bl) % 2; ones += b; zeros += 1 - b
print(f"identity holds on all {n0} side-0 addresses: {ok}")
print(f"e_1 addresses with bits 8, 9 set: {zeros + ones}; planted zeros {zeros}, ones {ones}; so c(e_1) lies in [-{ones}, {zeros}]")
reach = [sh for sh in range(-128, 129, 16) if sh and -ones <= -3 * sh / 2 <= zeros]
print(f"shift = -(2/3) c(e_1): nonzero multiples of 16 compatible with this bound: {reach}")
assert ok
