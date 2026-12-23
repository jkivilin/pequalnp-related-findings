#!/usr/bin/env python3
"""SP465 T01 on 6 inputs: job list. One line per composition: name, 6-input truth table (hex), the depth D(f) + D(g) - 1 at which a formula
would be a DEPTH DEFICIT. Shapes: (a) outer f on 3 inputs, inner g in {AND, OR, XOR} on 2; f over all functions depending on all inputs up to
permuting inputs and complementing the output (negating f's inputs is covered because it turns g into NOT g, and D(f o NOT g) appears as
another f with the same g). (b) outer f in {AND, XOR} on 2 inputs, inner g on 3 inputs depending on all inputs, up to permuting and negating g's
inputs (OR outer is the complement-dual of AND outer with NOT g, which is in the list). Parity o parity is skipped (forced).
Memory: tables of 256 bytes and small lists."""
import numpy as np, itertools
D3 = np.load('out/depth3.npy'); D2 = np.load('out/depth2.npy')
def tt(fn, n): return sum(fn(*[(t >> i) & 1 for i in range(n)]) << t for t in range(1 << n))
dep3 = lambda g: all(any(((g >> t) & 1) != ((g >> (t ^ (1 << i))) & 1) for t in range(8)) for i in range(3))
def img(f, p, neg, comp):
    g = 0
    for t in range(8):
        x = [(t >> i) & 1 for i in range(3)]; y = [x[p[i]] ^ neg[i] for i in range(3)]
        g |= (((f >> (y[0] | y[1] << 1 | y[2] << 2)) & 1) ^ comp) << t
    return g
P = list(itertools.permutations(range(3))); N3 = list(itertools.product((0, 1), repeat=3))
par3 = {0x96, 0x69}
G2 = {'AND': (0x8, lambda a, b: a & b), 'OR': (0xe, lambda a, b: a | b), 'XOR': (0x6, lambda a, b: a ^ b)}
seen = set()
for f in range(256):
    if not dep3(f): continue
    r = min(img(f, p, (0, 0, 0), c) for p in P for c in (0, 1))
    if r in seen: continue
    seen.add(r)
    F = lambda a, b, c, r=r: (r >> (a | b << 1 | c << 2)) & 1
    for gn, (gt, g) in G2.items():
        if r in par3 and gn == 'XOR': continue
        d = int(D3[r]) + int(D2[gt]) - 1
        print('f%02x_o_%s %x %d' % (r, gn, tt(lambda a, b, c, d_, e, h: F(g(a, b), g(c, d_), g(e, h)), 6), d))
seen = set()
for g in range(256):
    if not dep3(g): continue
    r = min(img(g, p, ng, 0) for p in P for ng in N3)
    if r in seen: continue
    seen.add(r)
    G = lambda a, b, c, r=r: (r >> (a | b << 1 | c << 2)) & 1
    for fn, (ft, f) in (('AND', G2['AND']), ('XOR', G2['XOR'])):
        if r in par3 and fn == 'XOR': continue
        d = int(D2[ft]) + int(D3[r]) - 1
        print('%s_o_g%02x %x %d' % (fn, r, tt(lambda a, b, c, d_, e, h: f(G(a, b, c), G(d_, e, h)), 6), d))
