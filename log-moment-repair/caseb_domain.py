"""Two-sector domain with DISJOINT type sets (case B; our reading of the 10:21Z post, not confirmed by pjscruggs).

Coordinates: 0 = selector a.  Side 0: type labels 1..L at coordinates 1..L, free bits L+1..2L and the common bits.
Side 1: type labels 1..L at coordinates L+1..2L, free bits 1..L and the common bits.  So each side's type labels are
free bits of the other side.  Two free blocks per side: the other side's label coordinates split in two halves, each
with one common bit.  H = the two common bits (one per block on either side).  A side has the good types
G = {0, e_L, v_2..v_L} with all free assignments and the extra type e_1 with the free assignments that have no
all-ones block.  T = 4."""
import itertools, os
L = int(os.environ.get('L', '7')); T = 4
K = 2 * L + 3
H = [2 * L + 1, 2 * L + 2]
h = (L + 1) // 2
TYPE = {0: list(range(1, L + 1)), 1: list(range(L + 1, 2 * L + 1))}
BLOCKS = {0: [TYPE[1][:h] + [H[0]], TYPE[1][h:] + [H[1]]], 1: [TYPE[0][:h] + [H[0]], TYPE[0][h:] + [H[1]]]}
F = [0, 1, 1, 1]
for i in range(4, L + 1): F.append(F[i - 1] + F[i - 3])
def e(i): return tuple(1 if q == i else 0 for q in range(1, L + 1))
def add(*vs): return tuple(sum(x) for x in zip(*vs))
G = [tuple([0] * L), e(L), add(e(2), e(1)), add(e(3), e(2))] + [add(e(i), e(i - 1), e(i - 3)) for i in range(4, L + 1)]
E1 = e(1)
NAMES = ['0', f'e_{L}', 'v_2', 'v_3'] + [f'v_{i}' for i in range(4, L + 1)] + ['e_1']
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
def monos(x, t=T):
    ones = [c for c in range(K) if x[c]]
    for d in range(t + 1):
        for S in itertools.combinations(ones, d): yield S
