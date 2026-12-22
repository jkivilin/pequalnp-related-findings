#!/usr/bin/env python3
"""Independent re-check of the formulas recorded in out/res.jsonl: parse each formula string (binary & and |,
literals x_i and ~x_i, constants 0 and 1, full parentheses), compute its depth, evaluate it on all inputs and
compare with the target. Self-contained; run with python3 -I."""
import json, sys, itertools
def parse(s):
    pos = 0
    def node():
        nonlocal pos
        if s[pos] == '(':
            pos += 1; a = node(); assert s[pos] == ' '; op = s[pos + 1]; assert op in '&|' and s[pos + 2] == ' '
            pos += 3; b = node(); assert s[pos] == ')'; pos += 1
            return (op, a, b)
        neg = False
        if s[pos] == '~': neg = True; pos += 1
        if s[pos] in '01':
            assert not neg; v = int(s[pos]); pos += 1; return ('c', v)
        assert s[pos] == 'x'; pos += 1; j = pos
        while pos < len(s) and s[pos].isdigit(): pos += 1
        return ('l', int(s[j:pos]), neg)
    t = node(); assert pos == len(s); return t
def depth(t): return 0 if t[0] in 'cl' else 1 + max(depth(t[1]), depth(t[2]))
def ev(t, x):
    if t[0] == 'c': return t[1]
    if t[0] == 'l': return x[t[1] - 1] ^ t[2]
    a, b = ev(t[1], x), ev(t[2], x)
    return a & b if t[0] == '&' else a | b
def target(func, x):
    w = sum(x); n = len(x)
    if func == 'par': return w & 1
    if func == 'maj': return int(2 * w > n)
    if func.startswith('thr:'): return int(w >= int(func[4:]))
    if func.startswith('mod3:'): return int(w % 3 == int(func[5:]))
    raise ValueError(func)
bad = 0
for line in open(sys.argv[1]):
    d = json.loads(line)
    if d.get('result') != 'SAT': continue
    t = parse(d['formula']); dp = depth(t)
    ok = all(ev(t, x) == target(d['func'], x) for x in itertools.product((0, 1), repeat=d['n'])) and dp <= d['D']
    bad += not ok
    print(f"{d['func']:7s} n={d['n']} D={d['D']} parsed_depth={dp} correct_on_all_inputs={ok}")
print("ALL OK" if not bad else f"{bad} FAILED")
