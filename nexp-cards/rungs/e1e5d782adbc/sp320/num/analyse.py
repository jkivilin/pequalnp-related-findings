#!/usr/bin/env python3
"""Self-contained (python3 -I analyse.py). Structure of the best n = 5 image found by general.py:
histogram of |line ∩ S| over K-lines, and for each rich line whether its points of S (with 0) form an
F2-subspace, and the letters' positions on K-lines."""
import numpy as np
from collections import Counter
n = 5; POLY = 0x25; q = 1 << n; N = q - 1
exp = [0] * (2 * N); v = 1
for i in range(N):
    exp[i] = v; v <<= 1
    if v & q: v ^= POLY
exp[N:] = exp[:N]; log = {exp[i]: i for i in range(N)}
def fm(a, E): return exp[log[a] + log[E]] if E else 0
def vm(a, s): m = q - 1; return fm(a, s & m) | (fm(a, (s >> n) & m) << n) | (fm(a, s >> (2 * n)) << (2 * n))
L = [0x13ca, 0x68c1, 0x5c92, 0x4b08, 0x5537, 0x4b58, 0x4582, 0x3e4b, 0x61d9, 0x6b0, 0x2d01, 0x5a86, 0x1c9f, 0x1c7f, 0x5269]
pts = {0}
for i in range(n): pts = {p ^ c for p in pts for c in [0] + L[3 * i: 3 * i + 3]}
S = pts - {0}
def canon(s): return min(vm(exp[j], s) for j in range(N))
lines = Counter(canon(s) for s in S)
print("points", len(S), "lines met", len(lines), "histogram of |line ∩ S| (nonzero points):", sorted(Counter(lines.values()).items()))
def is_subspace(P):
    P = set(P) | {0}
    return all((a ^ b) in P for a in P for b in P)
sub = Counter(); 
for c, m in lines.items():
    if m >= 3:
        P = [vm(exp[j], c) for j in range(N) if vm(exp[j], c) in S]
        sub[(m, is_subspace(P))] += 1
print("rich lines (m >= 3): (size, is subspace) -> count:", sorted(sub.items()))
print("points on lines with m >= 6:", sum(m for m in lines.values() if m >= 6), "of", len(S))
# letters and their lines
ll = [canon(p) for p in L]
print("letters on K-lines: number of distinct lines among the 15 letters:", len(set(ll)), "sizes", sorted(Counter(ll).values(), reverse=True))
for c in set(ll):
    idx = [k for k in range(15) if ll[k] == c]
    if len(idx) > 1:
        ratios = sorted(log[[a for a in exp[:N] if vm(a, c) == L[k]][0]] for k in idx)
        print("  line with letters", [(k // 3, k % 3) for k in idx], "exponents of the letters on it:", ratios)
