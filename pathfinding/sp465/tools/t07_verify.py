#!/usr/bin/env python3
"""SP465: independent check of a claimed counterexample to T07 on 6 inputs (a monotone f with a De Morgan formula below its monotone depth).
(1) own recursive-descent parser: the recorded formula computes f on all 64 inputs; its depth; f is monotone and depends on all inputs.
(2) NO SOLVER: monotone depth of f is at least 5, by closure: build the set S_3 of all monotone functions of 6 inputs with a monotone formula of
    depth at most 3 (level by level inside 64-bit truth tables), then test whether f = a AND b or a OR b with a, b in S_3.
MEMORY: S_3 is an array of 64-bit integers (sized in the output); pair steps are chunked (256 rows). Run under fate.
Usage: t07_verify.py HEX 'FORMULA'"""
import sys, numpy as np
f = int(sys.argv[1], 16); s = sys.argv[2]
pos = [0]
def ws():
    while pos[0] < len(s) and s[pos[0]] == ' ': pos[0] += 1
def atom():
    ws(); c = s[pos[0]]
    if c == '(':
        pos[0] += 1; a = atom(); ws(); op = s[pos[0]]; assert op in '&|'; pos[0] += 1; b = atom(); ws(); assert s[pos[0]] == ')'; pos[0] += 1; return (op, a, b)
    if c in '01': pos[0] += 1; return ('c', int(c))
    neg = False
    if c == '~': neg = True; pos[0] += 1
    assert s[pos[0]] == 'x'; pos[0] += 1; j = pos[0]
    while pos[0] < len(s) and s[pos[0]].isdigit(): pos[0] += 1
    return ('v', int(s[j:pos[0]]), neg)
T = atom(); ws(); assert pos[0] == len(s)
def ev(t, x):
    if t[0] == 'c': return t[1]
    if t[0] == 'v': return x[t[1] - 1] ^ (1 if t[2] else 0)
    a, b = ev(t[1], x), ev(t[2], x); return a & b if t[0] == '&' else a | b
def depth(t): return 0 if t[0] in 'cv' else 1 + max(depth(t[1]), depth(t[2]))
def negs(t): return (1 if t[0] == 'v' and t[2] else 0) if t[0] in 'cv' else negs(t[1]) + negs(t[2])
ok = all(ev(T, [(m >> i) & 1 for i in range(6)]) == (f >> m) & 1 for m in range(64))
mono = all(((f >> m) & 1) <= ((f >> (m | (1 << i))) & 1) for m in range(64) for i in range(6))
dep = all(any(((f >> m) & 1) != ((f >> (m ^ (1 << i))) & 1) for m in range(64)) for i in range(6))
print('formula computes f on all 64 inputs:', ok, '| formula depth:', depth(T), '| negated leaves:', negs(T), '| f monotone:', mono, '| depends on all 6 inputs:', dep)
FULL = np.uint64(0xFFFFFFFFFFFFFFFF)
var = [sum(1 << t for t in range(64) if (t >> i) & 1) for i in range(6)]
S = np.unique(np.array([0, 0xFFFFFFFFFFFFFFFF] + var, dtype=np.uint64))
for d in (1, 2, 3):
    new = [S]
    for a0 in range(0, len(S), 256):
        a = S[a0:a0 + 256, None]
        new.append(np.unique(a & S[None, :])); new.append(np.unique(a | S[None, :]))
    S = np.unique(np.concatenate(new))
    print('monotone functions of 6 inputs with monotone depth <=', d, ':', len(S))
F = np.uint64(f)
in3 = bool(np.any(S == F))
below = S[(S & ~F) == 0]; above = S[(S | F) == S]            # a <= f ; a >= f
found = False
for a0 in range(0, len(below), 256):
    if np.any((below[a0:a0 + 256, None] | below[None, :]) == F): found = True; break
if not found:
    for a0 in range(0, len(above), 256):
        if np.any((above[a0:a0 + 256, None] & above[None, :]) == F): found = True; break
print('f has monotone depth <= 3:', in3, '| candidates below f:', len(below), 'above f:', len(above), '| f = a op b with a, b of monotone depth <= 3:', found)
print('CONCLUSION: monotone depth of f is', '<= 4' if (found or in3) else '>= 5', '; De Morgan depth of f is <=', depth(T))
