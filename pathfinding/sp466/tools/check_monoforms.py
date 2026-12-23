#!/usr/bin/env python3
"""SP466: independent check of out/T07_6_mono_formulas.jsonl: every record's formula is monotone (no negated leaf), has depth at most the stated depth, and computes
the stated truth table on all 64 inputs. Own parser. Also checks that the set of truth tables is exactly the class list with the expected depths."""
import json, sys
def parse(s):
    pos = [0]
    def ws():
        while pos[0] < len(s) and s[pos[0]] == ' ': pos[0] += 1
    def atom():
        ws(); c = s[pos[0]]
        if c == '(':
            pos[0] += 1; a = atom(); ws(); op = s[pos[0]]; assert op in '&|'; pos[0] += 1; b = atom(); ws(); assert s[pos[0]] == ')'; pos[0] += 1; return (op, a, b)
        if c in '01': pos[0] += 1; return ('c', int(c))
        assert c == 'x', 'negated or unknown leaf'
        pos[0] += 1; j = pos[0]
        while pos[0] < len(s) and s[pos[0]].isdigit(): pos[0] += 1
        return ('v', int(s[j:pos[0]]))
    T = atom(); ws(); assert pos[0] == len(s); return T
def table(t):                      # 64-bit truth table of a monotone formula
    if t[0] == 'c': return 0xFFFFFFFFFFFFFFFF if t[1] else 0
    if t[0] == 'v': return VAR[t[1] - 1]
    a, b = table(t[1]), table(t[2]); return a & b if t[0] == '&' else a | b
def depth(t): return 0 if t[0] in 'cv' else 1 + max(depth(t[1]), depth(t[2]))
VAR = [sum(1 << m for m in range(64) if (m >> i) & 1) for i in range(6)]
want = {l.split()[0]: int(l.split()[1]) for l in open('out/T07_6_monoform_jobs.txt')}
seen = {}; bad = 0
for l in open('out/T07_6_mono_formulas.jsonl'):
    r = json.loads(l)
    try:
        T = parse(r['formula']); ok = (table(T) == int(r['tt'], 16)) and depth(T) <= r['depth'] and r['result'] == 'SAT'
    except Exception: ok = False
    bad += (not ok); seen[r['tt']] = r['depth']
print('records', len(seen), '| incorrect', bad, '| same classes and depths as the job list:', seen == want)
