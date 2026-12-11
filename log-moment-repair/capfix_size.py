#!/usr/bin/env python3
"""Size comparison of the 15:33Z capacity fixture at full scale, in exact integers (standard library only).
u = 80, k = 12001, l = 5760, t = 14; 480 common free labels; per sector 6240 free labels in 1040 six-blocks.
H = first 10 common labels, the h-th in position one of block h; the other positions are filled in coordinate
order, so in sector 0 block 1 is (H_1, T_1[1], ..., T_1[5]).  J_* = H + {T_1[1], T_1[2]} (12 labels)."""
u = 80; k = 150 * u + 1; l = 72 * u; t = 14; common = 480
assert k == 12001 and l == 5760 and k == 1 + 2 * l + common
free = l + common; assert free == 6240 and free % 6 == 0; blocks = free // 6; assert blocks == 1040
assert (k - 1).bit_length() == t
F = [0, 1, 1, 1]
for j in range(4, l + 1): F.append(F[j - 1] + F[j - 3])
P1 = F[l] * F[l - 1]; P2 = F[l - 1] ** 2; P3 = P1 // 2
# e_1 addresses of sector 0 on the face y_{J_*} = 1: block 1 has three bits set (7 legal completions),
# blocks 2..10 one bit set (31 each), the other 1030 blocks are free (63 each)
face = 7 * 31 ** 9 * 63 ** 1030
allE1 = 63 ** blocks
cube = 2 ** (free - 12)
bl = lambda x: x.bit_length()
print(f'F_l has {bl(F[l])} bits, F_(l-1) has {bl(F[l-1])} bits')
print(f'F_l * F_(l-1)      : {bl(P1)} bits')
print(f'F_(l-1)^2          : {bl(P2)} bits   (the largest index found on our small models, DONE.md section 7)')
print(f'F_l * F_(l-1) / 2  : {bl(P3)} bits   (the 10:21Z post)')
print(f'legal e_1 addresses on the face y_J* = 1 : {bl(face)} bits   = 7 * 31^9 * 63^1030')
print(f'all legal e_1 addresses (63^1040)        : {bl(allE1)} bits')
print(f'unrestricted cube on the other free bits : {bl(cube)} bits   = 2^{free - 12}')
for name, P in (('F_l * F_(l-1)', P1), ('F_(l-1)^2', P2), ('F_l * F_(l-1) / 2', P3)):
    print(f'{name} > face count: {P > face};  > 63^1040: {P > allE1};  > 2^{free - 12}: {P > cube};  quotient by the face count has {bl(P // face)} bits')
print(f'eta = 2^(-k/4) = 2^(-{k / 4})')
