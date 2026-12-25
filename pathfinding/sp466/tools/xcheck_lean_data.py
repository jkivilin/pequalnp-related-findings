#!/usr/bin/env python3
"""SP466: independent cross-check of the data in the Lean file (written separately; no code shared with
pattern_cert.py or gen_lean_data.py). Tables are 64-tuples of 0/1 indexed by the input t (x_i = bit i of t);
levels are built by a worklist over unordered pairs; minimal true / maximal false points by one-bit neighbours.
usage: python3 -I xcheck_lean_data.py SP466.lean"""
import re, sys
from itertools import combinations_with_replacement

src = open(sys.argv[1]).read()

def nat(text):
    return int(text, 0)

def get_nat(name):
    return nat(re.search(r'^def %s : Nat := (0x[0-9a-f]+|\d+)\s*$' % name, src, re.M).group(1))

def get_list(name):
    body = re.search(r'^def %s : List Nat := \[([^\]]*)\]' % name, src, re.M | re.S).group(1)
    return [nat(v) for v in body.replace('\n', ' ').split(',') if v.strip()]

def tup(n):
    return tuple((n >> t) & 1 for t in range(64))

def num(z):
    return sum(b << t for t, b in enumerate(z))

problems = []
def need(cond, what):
    print(('ok   ' if cond else 'FAIL ') + what)
    if not cond:
        problems.append(what)

# f6 as stated, and the data constants
f6_stmt = nat(re.search(r'def f6 \(x : Fin 6 → Bool\) : Bool := Nat\.testBit (0x[0-9a-f]+) \(idx x\)', src).group(1))
F6 = get_nat('F6'); f = tup(F6)
need(f6_stmt == F6 == 0xe8a8e800e8888000, 'f6 in the statement = F6 = 0xe8a8e800e8888000')
need(get_nat('NF6') == num(tuple(1 - b for b in f)), 'NF6 is the complement of F6 on 64 bits')
need(get_nat('ALL64') == num((1,) * 64), 'ALL64 is 64 ones')
var_cases = dict((int(i), nat(v)) for i, v in re.findall(r'^  \| (\d) => (0x[0-9a-f]+)$', src, re.M))
xs = [tuple((t >> i) & 1 for t in range(64)) for i in range(6)]
need(sorted(var_cases) == list(range(6)) and all(tup(var_cases[i]) == xs[i] for i in range(6)), 'VAR i is the table of x_(i+1)')

# monotonicity of f6, minimal true points, maximal false points
need(all(f[t] <= f[t | (1 << i)] for t in range(64) for i in range(6)), 'f6 is monotone')
mins = [t for t in range(64) if f[t] and all(not f[t & ~(1 << i)] for i in range(6) if (t >> i) & 1)]
maxs = [t for t in range(64) if not f[t] and all(f[t | (1 << i)] for i in range(6) if not (t >> i) & 1)]
need(get_list('MINS') == mins and len(mins) == 8, 'MINS = the 8 minimal true points (ascending)')
need(get_list('MAXS') == maxs and len(maxs) == 9, 'MAXS = the 9 maximal false points (ascending)')

# levels by worklist
AND = lambda a, b: tuple(p & q for p, q in zip(a, b))
OR = lambda a, b: tuple(p | q for p, q in zip(a, b))
lev = [{(0,) * 64, (1,) * 64, *xs}]
for d in range(3):
    cur = sorted(lev[-1])
    nxt = set(cur)
    for a, b in combinations_with_replacement(cur, 2):
        nxt.add(AND(a, b)); nxt.add(OR(a, b))
    lev.append(nxt)
print('level sizes:', [len(s) for s in lev])
need([len(s) for s in lev] == [8, 38, 498, 38212], 'level sizes 8, 38, 498, 38212')

L0 = get_list('L0'); L1 = get_list('L1')
l2x = [tuple(nat(v) for v in m) for m in re.findall(r'^  \((\d+), (\d+), (\d+)\)', src, re.M)]
L2 = [m[0] for m in l2x]
for name, L, S in (('L0', L0, lev[0]), ('L1', L1, lev[1]), ('L2', L2, lev[2])):
    need(L == sorted(L) and len(L) == len(set(L)) and {tup(n) for n in L} == S,
         '%s in the Lean file (%d numbers, sorted, distinct) is exactly the level' % (name, len(L)))

def pattern(z, pts):
    return sum(z[p] << k for k, p in enumerate(pts))

need(all(po == pattern(tup(n), mins) and pa == pattern(tup(n), maxs) for n, po, pa in l2x),
     'the patterns stored with each L2 entry are its patterns on MINS and MAXS')

le = lambda a, b: all(p <= q for p, q in zip(a, b))
below = [z for z in lev[3] if le(z, f)]
above = [z for z in lev[3] if le(f, z)]
print('depth-3 tables below f6:', len(below), '| above f6:', len(above))
need((len(below), len(above)) == (284, 9593), '284 below and 9,593 above f6')
pi_or = sorted({pattern(z, mins) for z in below}); pi_and = sorted({pattern(z, maxs) for z in above})
need(get_list('PiOr') == pi_or and len(pi_or) == 77, 'PiOr in the Lean file = the 77 patterns of the tables below f6')
need(get_list('PiAnd') == pi_and and len(pi_and) == 211, 'PiAnd in the Lean file = the 211 patterns of the tables above f6')
mo, ma = get_nat('MASKOR'), get_nat('MASKAND')
need([p for p in range(mo.bit_length()) if (mo >> p) & 1] == pi_or, 'MASKOR has exactly the bits of PiOr')
need([p for p in range(ma.bit_length()) if (ma >> p) & 1] == pi_and, 'MASKAND has exactly the bits of PiAnd')
need(not any(p | q == 255 for p in pi_or for q in pi_or), 'no two PiOr patterns cover all of MINS')
need(not any(p & q == 0 for p in pi_and for q in pi_and), 'no two PiAnd patterns are disjoint')
need(F6 not in {num(z) for z in lev[3]}, 'f6 is not in the depth-3 level')

print('CROSS-CHECK PASSED' if not problems else 'CROSS-CHECK FAILED: %d problem(s)' % len(problems))
sys.exit(1 if problems else 0)
