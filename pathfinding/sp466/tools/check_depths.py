#!/usr/bin/env python3
"""SP466: consistency of the class-by-class argument, read from the record files (no solver).
For every class depending on all six variables: either (a) a monotone formula at depth r (the restriction bound) was found: M = D = r;
or (b) it is one of the listed counterexamples; or (c) De Morgan instances were refuted at every depth from r up to M - 1, where M is the depth at which a
monotone formula was found. Then D >= M, so D = M. Also cross-checks the proof-check logs: every refuted (class, depth) pair has a VERIFIED line."""
import json, glob
r = {l.split()[0]: int(l.split()[1]) for l in open('out/T07_6_jobs.txt')}
mono_sat = {}; mono_unsat = set(); dm_unsat = set(); dm_sat = {}
for f in sorted(glob.glob('out/T07_6_mono_*.jsonl')):
    for l in open(f):
        x = json.loads(l)
        if x['result'] == 'SAT': mono_sat[x['tt']] = min(mono_sat.get(x['tt'], 99), x['depth'])
        else: mono_unsat.add((x['tt'], x['depth']))
for f in sorted(glob.glob('out/T07_6_dm_*.jsonl')):
    for l in open(f):
        x = json.loads(l)
        if x['result'] == 'SAT': dm_sat[x['tt']] = x['depth']
        else: dm_unsat.add((x['tt'], x['depth']))
ver = set()
for f in glob.glob('out/T07_6_drat_[0-9]*.log'):
    for l in open(f):
        p = l.split()
        if p[4] == 'UNSAT' and p[5] == 's' and p[6] == 'VERIFIED': ver.add((p[0], int(p[1])))
a = b = c = bad = 0
for tt, rr in r.items():
    if tt in dm_sat:
        b += 1
        assert dm_sat[tt] == rr and (tt, rr) in mono_unsat
        continue
    M = mono_sat.get(tt)
    if M is None: bad += 1; continue
    if M == rr: a += 1; continue
    if all((tt, d) in dm_unsat for d in range(rr, M)) and all((tt, d) in mono_unsat for d in range(rr, M)): c += 1
    else: bad += 1
print('classes', len(r), '| (a) M = D = r:', a, '| (b) counterexamples:', b, '| (c) refuted up to M - 1:', c, '| inconsistent:', bad)
print('refuted De Morgan (class, depth) pairs:', len(dm_unsat), '| with a VERIFIED proof-check line:', len(dm_unsat & ver), '| VERIFIED lines in all:', len(ver))
