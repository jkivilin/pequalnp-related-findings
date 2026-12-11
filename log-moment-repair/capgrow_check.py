#!/usr/bin/env python3
"""Exact checks of the finite claims in the 15:52Z post (standard library only; caseb_domain.py for check 2).
Types on l labels: 0, e_l, e_1, v_2 = e_2+e_1, v_3 = e_3+e_2, v_j = e_j+e_(j-1)+e_(j-3) (j >= 4).
r = the integer relation on the types with zero sum and zero first moment, normalised r(v_l) = 1.
w(P) = sum_z r(z) z_a z_b for a label pair P = {a, b}."""
import sys, json, itertools, os
from fractions import Fraction as Fr
def types(l):
    T = {'0': frozenset(), f'e{l}': frozenset({l}), 'e1': frozenset({1}), 'v2': frozenset({1, 2})}
    if l >= 3: T['v3'] = frozenset({2, 3})
    for j in range(4, l + 1): T[f'v{j}'] = frozenset({j, j - 1, j - 3})
    return T
def relation(l):
    """solve the coordinate equations from c = l downwards"""
    T = types(l); r = {f'v{l}': 1}
    r[f'e{l}'] = -1
    for c in range(l - 1, 1, -1):
        r[f'v{c}'] = -(r[f'v{c + 1}'] + (r[f'v{c + 3}'] if c + 3 <= l else 0))
    r['e1'] = -(r['v2'] + (r['v4'] if l >= 4 else 0))
    r['0'] = -sum(r.values())
    for c in range(1, l + 1): assert sum(r[n] for n, z in T.items() if c in z) == 0, c
    assert sum(r.values()) == 0
    return T, r
def pairvec(l):
    T, r = relation(l); w = {}
    for n, z in T.items():
        for a, b in itertools.combinations(sorted(z), 2): w[(a, b)] = w.get((a, b), 0) + r[n]
    return T, r, w
F = [0, 1, 1, 1]
def Fib(n):
    while len(F) <= n: F.append(F[-1] + F[-3])
    return F[n]
# 1. the type identity
bad = []
for l in range(4, 201):
    for n, z in types(l).items():
        val = (1 in z) - (1 in z and 2 in z) - (3 in z and 4 in z)
        if val != (1 if n == 'e1' else 0): bad.append((l, n))
print(f'1. 1_e1(z) = z1 - z1 z2 - z3 z4 on the type set: holds for every l in 4..200: {not bad}', bad[:3])
for l in (1, 2, 3):
    ok = all(((1 in z) - (1 in z and 2 in z) - (3 in z and 4 in z)) == (1 if n == 'e1' else 0) for n, z in types(l).items())
    print(f'   l = {l}: {ok}' + ('  (e_l = e_1 here)' if l == 1 else ''))
# 3. the bounds
worst1 = worst2 = Fr(0); okb = True
for l in list(range(4, 3001)) + [5760]:
    T, r, w = pairvec(l)
    s = sum(abs(v) for v in w.values()); mx = max(abs(v) for v in r.values())
    okb &= s <= 18 * Fib(l - 1) and mx <= 2 * Fib(l)
    worst1 = max(worst1, Fr(s, Fib(l - 1))); worst2 = max(worst2, Fr(mx, Fib(l)))
    if l == 5760: s5760, m5760 = s, mx
print(f'3. sum_P |w(P)| <= 18 F_(l-1) and max |r(z)| <= 2 F_l for l = 4..3000 and l = 5760: {okb}')
print(f'   largest ratios seen: sum|w| / F_(l-1) = {float(worst1):.4f}, max|r| / F_l = {float(worst2):.4f}')
print(f'   at l = 5760: sum|w| has {s5760.bit_length()} bits, 18 F_(l-1) has {(18 * Fib(5759)).bit_length()} bits; max|r| has {m5760.bit_length()} bits, 2 F_l has {(2 * Fib(5760)).bit_length()} bits')
T, r, w = pairvec(5760); print(f'   terminal adjacent pair (l-1, l): w = {w[(5759, 5760)]}')
# 2. comparison with the index tables, and the pointwise identity
for L in (6, 7, 8):
    fn = f'caseb-index-L{L}.json'
    if not os.path.exists(fn): continue
    T, r, w = pairvec(L); idx = {tuple(map(int, k.split(','))): v for k, v in json.load(open(fn))['index'].items()}
    lab0 = set(range(1, L + 1)); lab1 = set(range(L + 1, 2 * L + 1)); n = mism = 0
    for S, g in idx.items():
        P = tuple(c for c in S if c in lab0); Q = tuple(c - L for c in S if c in lab1)
        if len(P) == 2 and len(Q) == 2:
            n += 1; mism += g != abs(w.get(P, 0) * w.get(Q, 0))
    print(f'2. L = {L}: index of the side-0 split of row P+Q equals |w0(P) w1(Q)| on {n - mism} of {n} pair-by-pair rows (index 0 where the product is 0)')
os.environ['L'] = '7'
import caseb_domain as D
L = D.L; T, r, w = pairvec(L); names = list(T); base = [n for n in names if n != f'v{L}']
def affine(P):
    """the affine function of the type bits equal to z_a z_b on every type except v_l"""
    rows = [[Fr(1)] + [Fr(1 if c in T[n] else 0) for c in range(1, L + 1)] + [Fr(1 if set(P) <= T[n] else 0)] for n in base]
    m = len(rows)
    for c in range(m):
        p = next(i for i in range(c, m) if rows[i][c] != 0); rows[c], rows[p] = rows[p], rows[c]
        rows[c] = [v / rows[c][c] for v in rows[c]]
        for i in range(m):
            if i != c and rows[i][c] != 0: f = rows[i][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[c])]
    return [rows[i][m] for i in range(m)]
E = (L - 1, L); assert w[E] == 1
al = {P: affine(P) for P in itertools.combinations(range(1, L + 1), 2)}
integral = all(v.denominator == 1 for co in al.values() for v in co)
Y = D.addresses(); bad = 0; checked = 0
def zP(z, P): return z[P[0] - 1] * z[P[1] - 1]
def A(co, z): return co[0] + sum(co[c] * z[c - 1] for c in range(1, L + 1))
for x, side, z in Y:
    for P in al:
        for Q in al:
            # side 0: types on labels 1..L, free bits of Q at coordinates L+q; side 1: the other way round
            if side == 0:
                yQ = x[L + Q[0]] * x[L + Q[1]]
                C0 = zP(z, P) * yQ; R0 = A(al[P], z) * yQ; C1 = R1 = 0
                C0E = zP(z, E) * yQ; R0E = A(al[E], z) * yQ; C1E = R1E = 0; C1EE = 0
            else:
                yP = x[P[0]] * x[P[1]]; yE = x[E[0]] * x[E[1]]
                C1 = yP * zP(z, Q); R1 = yP * A(al[Q], z); C0 = R0 = 0
                C1E = yE * zP(z, Q); R1E = yE * A(al[Q], z); C0E = R0E = 0; C1EE = yE * zP(z, E)
            Tval = C0E + C1E - R0E - R1E
            checked += 1; bad += (C0 - R0 - w.get(P, 0) * Tval) != (-w.get(P, 0) * w.get(Q, 0) * C1EE)
print(f'2. pointwise identity C0 - R0 - w0(P) T(E0,Q) = -w0(P) w1(Q) C1(E0,E1) on the L = 7 domain: {checked - bad} of {checked} (address, P, Q) triples; '
      f'interpolating affine functions integral: {integral}')
# 4. the capacity fractions at k = 12001
cap_H1 = 31 ** 10 * 63 ** 1030; face = 7 * 31 ** 9 * 63 ** 1030
print(f'4. k = 12001: face / (H = 1 capacity) = {Fr(face, cap_H1)}; <= 1/4: {Fr(face, cap_H1) <= Fr(1, 4)}; >= 7/62: {Fr(face, cap_H1) >= Fr(7, 62)}')
