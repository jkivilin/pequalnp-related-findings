#!/usr/bin/env python3
"""SP465 T07 at 5 inputs, part 1: exact MONOTONE formula depth of every monotone function of 5 inputs, by closure inside the monotone
functions (there are 7,581 of them, the Dedekind number M(5)), and a job list: one representative per class under permuting inputs, of
those depending on all 5 inputs, with the question "is there a De Morgan formula (negations allowed) of depth mdepth - 1?".
MEMORY: truth tables are 32-bit; the pairwise step is chunked: 256 x 7,581 x 4 bytes = 7.8 MB per temporary. Run under fate."""
import numpy as np, itertools, json
R = 32; FULL = (1 << 32) - 1
var = [sum(1 << t for t in range(R) if (t >> i) & 1) for i in range(5)]
depth = {0: 0, FULL: 0}
for v in var: depth[v] = 0
d = 0
while True:
    d += 1
    known = np.array(sorted(depth), dtype=np.uint32); prev = np.array(sorted(f for f, k in depth.items() if k == d - 1), dtype=np.uint32)
    new = set()
    for s in range(0, len(prev), 256):
        a = prev[s:s + 256, None]
        new.update(np.unique(a & known[None, :]).tolist()); new.update(np.unique(a | known[None, :]).tolist())
    new = [f for f in new if f not in depth]
    if not new: break
    for f in new: depth[f] = d
hist = {}
for f, k in depth.items(): hist[k] = hist.get(k, 0) + 1
print('monotone functions of 5 inputs:', len(depth), '(Dedekind number 7581) | monotone depth histogram:', dict(sorted(hist.items())))
def dep_all(f): return all(any(((f >> t) & 1) != ((f >> (t ^ (1 << i))) & 1) for t in range(R)) for i in range(5))
perms = list(itertools.permutations(range(5)))
pm = [[sum(((t >> i) & 1) << p[i] for i in range(5)) for t in range(R)] for p in perms]
seen = set(); jobs = []
for f in sorted(depth):
    if f in seen: continue
    orb = set()
    for m in pm:
        g = 0
        for t in range(R): g |= ((f >> m[t]) & 1) << t
        orb.add(g)
    seen |= orb
    if dep_all(f): jobs.append((min(orb), len(orb), depth[f]))
with open('out/T07_jobs.txt', 'w') as fh:
    for r, o, k in sorted(jobs, key=lambda x: (x[2], x[0])): fh.write('%08x %d %d\n' % (r, o, k))
h2 = {}
for r, o, k in jobs: h2[k] = h2.get(k, 0) + 1
print('classes depending on all 5 inputs:', len(jobs), '| by monotone depth:', dict(sorted(h2.items())))
np.save('out/mono5_tables.npy', np.array(sorted(depth), dtype=np.uint32)); json.dump({('%08x' % f): k for f, k in depth.items()}, open('out/mono5_depth.json', 'w'))
