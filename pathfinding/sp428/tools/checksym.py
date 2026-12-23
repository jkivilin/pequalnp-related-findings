#!/usr/bin/env python3
"""Independent check of recorded formulas for symmetric targets sym:V (self-contained; python3 -I).
Own recursive-descent parser over 0, 1, xK, ~xK, &, |, parentheses; evaluates on all inputs; reports depth."""
import json, sys
def parse(s):
    pos = [0]
    def ws():
        while pos[0] < len(s) and s[pos[0]] == ' ': pos[0] += 1
    def atom():
        ws(); c = s[pos[0]]
        if c == '(':
            pos[0] += 1; a = atom(); ws(); op = s[pos[0]]; assert op in '&|'; pos[0] += 1; b = atom(); ws()
            assert s[pos[0]] == ')'; pos[0] += 1; return (op, a, b)
        if c in '01': pos[0] += 1; return ('c', int(c))
        neg = False
        if c == '~': neg = True; pos[0] += 1
        assert s[pos[0]] == 'x'; pos[0] += 1; j = pos[0]
        while pos[0] < len(s) and s[pos[0]].isdigit(): pos[0] += 1
        return ('v', int(s[j:pos[0]]), neg)
    t = atom(); ws(); assert pos[0] == len(s); return t
def ev(t, x):
    if t[0] == 'c': return t[1]
    if t[0] == 'v': return x[t[1] - 1] ^ (1 if t[2] else 0)
    a, b = ev(t[1], x), ev(t[2], x); return a & b if t[0] == '&' else a | b
def depth(t): return 0 if t[0] in 'cv' else 1 + max(depth(t[1]), depth(t[2]))
bad = 0; n_ok = 0
for path in sys.argv[1:]:
    for line in open(path):
        r = json.loads(line)
        if r.get('result') != 'SAT': continue
        n = r['n']; V = r['func'][4:]; t = parse(r['formula'])
        ok = all(ev(t, [(m >> i) & 1 for i in range(n)]) == int(V[bin(m).count('1')]) for m in range(1 << n)) and depth(t) <= r['D']
        n_ok += ok; bad += (not ok)
        print(r['func'], 'n', n, 'D', r['D'], 'depth', depth(t), 'OK' if ok else 'WRONG')
print('checked', n_ok + bad, 'wrong', bad)
