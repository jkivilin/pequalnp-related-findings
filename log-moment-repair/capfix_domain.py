"""Scaled-down analog of the 15:33Z capacity fixture (our construction; see DONE.md section 10 for what is scaled).

Coordinates: 0 = selector.  T_0 = coordinates 1..L, T_1 = L+1..2L, common labels after that.  In sector i the types
use T_i (0, e_L, e_1, v_2..v_L as in the post) and all other labels are free, in blocks of B bits: the h-th label of
H sits in position one of block h, the remaining positions are filled in coordinate order (other sector's labels,
then the common labels not in H).  At type e_1 no free block is all ones.  J_* = H + {T_1[1], T_1[2]}.
Planted table: parity of the free bits, except 0 on the face (sector 0, type e_1, y_{J_*} = 1).
Defaults: L = 7, B = 4, one common label (which is H), degree t = 5 (so |H| = t - 4 as at full scale)."""
import itertools, os
L = int(os.environ.get('L', '7')); B = int(os.environ.get('B', '4')); NC = int(os.environ.get('NC', '1'))
NH = int(os.environ.get('NH', '1')); T = NH + 4
K = 2 * L + 1 + NC
TYPE = {0: list(range(1, L + 1)), 1: list(range(L + 1, 2 * L + 1))}
COMMON = list(range(2 * L + 1, 2 * L + 1 + NC)); H = COMMON[:NH]
assert (L + NC) % B == 0
NB = (L + NC) // B; assert NH <= NB
def blocks(side):
    rest = TYPE[1 - side] + COMMON[NH:]; out = []; p = 0
    for b in range(NB):
        blk = [H[b]] if b < NH else []
        while len(blk) < B: blk.append(rest[p]); p += 1
        out.append(blk)
    assert p == len(rest)
    return out
BLOCKS = {0: blocks(0), 1: blocks(1)}
JSTAR = H + [TYPE[1][0], TYPE[1][1]]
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
def on_face(x, side, z): return side == 0 and z == E1 and all(x[c] for c in JSTAR)
def planted(x, side, z):
    if on_face(x, side, z): return 0
    return sum(x[c] for b in BLOCKS[side] for c in b) % 2
def monos(x, t=T):
    ones = [c for c in range(K) if x[c]]
    for d in range(t + 1):
        for S in itertools.combinations(ones, d): yield S
