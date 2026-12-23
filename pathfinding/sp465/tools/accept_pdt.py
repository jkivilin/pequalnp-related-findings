#!/usr/bin/env python3
"""SP465: acceptance test of the C engine against every record of the reference implementation (out/pdt1.jsonl, out/pdt2.jsonl).
Memory: the C runs use a table of 2^21 entries (at most 84 MB at N = 7). Run under fate."""
import json, subprocess, sys
ref = {}
for f in ('out/pdt1.jsonl', 'out/pdt2.jsonl'):
    for l in open(f):
        try: r = json.loads(l)
        except Exception: continue
        ref[(r['formula'], r['mode'])] = (r['n'], r['leaves'], r['depth'], r['states'])
ok = bad = 0
with open('out/accept_pdt.log', 'w') as log:
    for (spec, mode), (n, leaves, depth, states) in sorted(ref.items()):
        dump = subprocess.run([sys.executable, '-I', 'tools/pdt2.py', spec, 'dump'], capture_output=True, text=True, check=True).stdout
        out = subprocess.run(['bin/pdt%d' % n, mode, '21'], input=dump, capture_output=True, text=True)
        try: r = json.loads(out.stdout)
        except Exception: r = {'leaves': None, 'depth': None, 'states': None}
        good = (r['leaves'], r['depth']) == (leaves, depth)
        ok += good; bad += (not good)
        log.write('%s %s n=%d reference %s/%s (%s states) C %s/%s (%s states) %s\n' % (spec, mode, n, leaves, depth, states, r['leaves'], r['depth'], r['states'], 'OK' if good else 'MISMATCH ' + out.stderr.strip()))
print('acceptance: %d records, %d agree, %d mismatches' % (ok + bad, ok, bad))
