#!/usr/bin/env python3
"""SP466: solver-free certification of every listed counterexample class (lines "HEX FORMULA" in out/T07_6_counterexamples.txt):
(1) own parser: the formula computes f on all 64 inputs, has depth 4; count of negated leaves; f monotone, depends on all 6 variables;
(2) M(f) >= 5 by closure: f is not of monotone depth <= 3 and not the AND / OR of two monotone functions of monotone depth <= 3;
(3) D(f) >= 4 by closure: f is not of De Morgan depth <= 2 and not the AND / OR of two functions of De Morgan depth <= 2;
(4) orbit size under the 720 permutations of the variables.
Memory: S_3 (38,212 monotone functions) and the 6,724 functions of De Morgan depth <= 2 as 64-bit arrays; pair steps in chunks. Run under fate."""
import sys, itertools, numpy as np
def parse(s):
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
    T = atom(); ws(); assert pos[0] == len(s); return T
def ev(t, x):
    if t[0] == 'c': return t[1]
    if t[0] == 'v': return x[t[1] - 1] ^ (1 if t[2] else 0)
    a, b = ev(t[1], x), ev(t[2], x); return a & b if t[0] == '&' else a | b
def depth(t): return 0 if t[0] in 'cv' else 1 + max(depth(t[1]), depth(t[2]))
def negs(t): return (1 if t[0] == 'v' and t[2] else 0) if t[0] in 'cv' else negs(t[1]) + negs(t[2])
var = [sum(1 << t for t in range(64) if (t >> i) & 1) for i in range(6)]
FULLI = 0xFFFFFFFFFFFFFFFF
def close(S, levels):
    for _ in range(levels):
        new = [S]
        for a0 in range(0, len(S), 256):
            a = S[a0:a0 + 256, None]; new.append(np.unique(a & S[None, :])); new.append(np.unique(a | S[None, :]))
        S = np.unique(np.concatenate(new))
    return S
S3 = close(np.unique(np.array([0, FULLI] + var, dtype=np.uint64)), 3)
DM2 = close(np.unique(np.array([0, FULLI] + var + [v ^ FULLI for v in var], dtype=np.uint64)), 2)
print('monotone depth <= 3:', len(S3), '| De Morgan depth <= 2:', len(DM2))
def not_one_more(S, f):
    F = np.uint64(f)
    if np.any(S == F): return False
    below = S[(S & ~F) == 0]; above = S[(S | F) == S]
    for a0 in range(0, len(below), 256):
        if np.any((below[a0:a0 + 256, None] | below[None, :]) == F): return False
    for a0 in range(0, len(above), 256):
        if np.any((above[a0:a0 + 256, None] & above[None, :]) == F): return False
    return True
perms = list(itertools.permutations(range(6)))
pm = [[sum(((t >> i) & 1) << p[i] for i in range(6)) for t in range(64)] for p in perms]
allok = True; total = 0
for line in open(sys.argv[1]):
    hx, s = line.split(' ', 1); f = int(hx, 16); T = parse(s.strip())
    ok_formula = all(ev(T, [(m >> i) & 1 for i in range(6)]) == (f >> m) & 1 for m in range(64))
    mono = all(((f >> m) & 1) <= ((f >> (m | (1 << i))) & 1) for m in range(64) for i in range(6))
    dep = all(any(((f >> m) & 1) != ((f >> (m ^ (1 << i))) & 1) for m in range(64)) for i in range(6))
    m5 = not_one_more(S3, f); d4 = not_one_more(DM2, f)
    orbit = len({sum(((f >> m[t]) & 1) << t for t in range(64)) for m in pm}); total += orbit
    good = ok_formula and mono and dep and m5 and d4 and depth(T) == 4
    allok &= good
    print(hx, 'formula ok', ok_formula, 'depth', depth(T), 'negated leaves', negs(T), 'monotone', mono, 'all vars', dep, 'M>=5', m5, 'D>=4', d4, 'ones in truth table', bin(f).count('1'), 'orbit', orbit, 'OK' if good else 'PROBLEM')
print('ALL OK' if allok else 'SOME PROBLEM', '| functions in these classes:', total)
