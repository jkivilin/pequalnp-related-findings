"""The small two-sector domain for job 2, case (A): l = 8, j = 4, t = 4, two blocks of four free bits per side.

Coordinates (17): 0 = selector a.  Side 0 (a = 0): type labels 1..8 at coordinates 1..8; free bits 9..16 in the
blocks {9,10,11,15} and {12,13,14,16}.  Side 1 (a = 1): its type labels 3,4 sit at coordinates 4,5 (the shared pair:
the adjacent pair of v_5 on side 0 and of v_4 on side 1) and its labels 1,2,5,6,7,8 at coordinates 9..14; its free
bits are 1,2,3,6,7,8,15,16 in the blocks {1,2,3,15} and {6,7,8,16}.  H = {15, 16}: common free bits, one per block on
either side.  A side has the good types G = {0, e_8, v_2..v_8} with all free assignments and the extra type e_1 with
the free assignments that have no all-ones block."""
import itertools
import os
L = 8; T = 4
CB = int(os.environ.get('BLOCK', '4'))          # bits per free block (default 4: the 17-coordinate domain)
NC = CB - 3                                     # common free bits per block
K = 15 + 2 * NC
TYPE = {0: [1, 2, 3, 4, 5, 6, 7, 8], 1: [9, 10, 4, 5, 11, 12, 13, 14]}        # coordinate of type label 1..8
COMMON = [[15 + b * NC + i for i in range(NC)] for b in range(2)]
BLOCKS = {0: [[9, 10, 11] + COMMON[0], [12, 13, 14] + COMMON[1]], 1: [[1, 2, 3] + COMMON[0], [6, 7, 8] + COMMON[1]]}
H = [COMMON[0][0], COMMON[1][0]]
SHARED = (4, 5)
F = [0, 1, 1, 1]
for i in range(4, L + 1): F.append(F[i - 1] + F[i - 3])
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
def planted(x, side):
    """the planted Boolean table: parity of the free bits of the side"""
    return sum(x[c] for b in BLOCKS[side] for c in b) % 2
def monos(x, t=T):
    ones = [c for c in range(K) if x[c]]
    for d in range(t + 1):
        for S in itertools.combinations(ones, d): yield S

def planted2(x, side, z):
    """second planted table: 1 on the extra type, parity of the free bits on the good types"""
    return 1 if z == E1 else planted(x, side)

def planted3(x, side, z):
    """third planted table: on the extra type, 1 exactly where both H bits are 1; parity of the free bits on the good types"""
    return (1 if all(x[c] for c in H) else 0) if z == E1 else planted(x, side)
