#!/usr/bin/env python3
"""SP465 T07 at 6 inputs, stages 0 and 1 (tables, no solver). See DESIGN-T07-6.md.
MEMORY: arrays of 7,828,354 uint64 (63 MB each), about 8 alive at the peak; pair generation in chunks of 256 x 7,581 booleans. Run under fate, cap 4 GB."""
import numpy as np, json, itertools
T5 = np.load('out/mono5_tables.npy').astype(np.uint64)                       # the 7,581 monotone functions of 5 inputs, 32-bit truth tables
d5 = {int(k, 16): v for k, v in json.load(open('out/mono5_depth.json')).items()}
# all monotone functions of 6 inputs: f = f0 on x6 = 0, f1 on x6 = 1, with f0 <= f1 pointwise
parts = []
for s in range(0, len(T5), 256):
    a = T5[s:s + 256, None]; b = T5[None, :]
    ok = (a & ~b) == 0                                                         # a <= b
    i, j = np.nonzero(ok)
    parts.append(T5[s:s + 256][i] | (T5[j] << np.uint64(32)))
F = np.concatenate(parts); del parts
print('monotone functions of 6 inputs:', len(F), '(Dedekind number 7,828,354)')
# canonical form under permutations of the 6 inputs: running minimum over all 720, by adjacent swaps (Steinhaus-Johnson-Trotter order)
def swap_adjacent(x, i):                                                       # exchange variables i and i + 1 in every truth table of the array
    s = 1 << i
    m = sum(1 << t for t in range(64) if (t >> i) & 1 and not (t >> (i + 1)) & 1)   # points with x_i = 1, x_(i+1) = 0
    m = np.uint64(m); sh = np.uint64(s)
    t = ((x >> sh) ^ x) & m                                                   # delta swap between positions p and p + s for p in m (p + s has x_i = 0, x_(i+1) = 1)
    return x ^ t ^ (t << sh)
def sjt(n):                                                                    # sequence of adjacent transpositions visiting all n! permutations
    perm = list(range(n)); dirs = [-1] * n; seq = []
    while True:
        mob = -1
        for k in range(n):
            j = k + dirs[k]
            if 0 <= j < n and perm[j] < perm[k] and (mob < 0 or perm[k] > perm[mob]): mob = k
        if mob < 0: break
        j = mob + dirs[mob]; seq.append(min(mob, j)); v = perm[mob]
        perm[mob], perm[j] = perm[j], perm[mob]; dirs[mob], dirs[j] = dirs[j], dirs[mob]
        for k in range(n):
            if perm[k] > v: dirs[k] = -dirs[k]
    return seq
seq = sjt(6); assert len(seq) == 719
# self-test of swap_adjacent against the definition, on a few arbitrary truth tables
_test = np.array([0x0123456789ABCDEF, 0xFEDCBA9876543210, 0x8000000000000001, 0x00000000FFFF0F33], dtype=np.uint64)
for _i in range(5):
    _got = swap_adjacent(_test, _i)
    for _a, _b in zip(map(int, _test), map(int, _got)):
        _want = 0
        for _t in range(64):
            _u = _t; _bi, _bj = (_t >> _i) & 1, (_t >> (_i + 1)) & 1
            _u = (_t & ~((1 << _i) | (1 << (_i + 1)))) | (_bj << _i) | (_bi << (_i + 1))
            _want |= ((_a >> _u) & 1) << _t
        assert _want == _b, 'swap_adjacent is wrong'
cur = F.copy(); best = F.copy()
for i in seq:
    cur = swap_adjacent(cur, i); np.minimum(best, cur, out=best)
reps = np.unique(best)
print('classes under permutations of the inputs:', len(reps), '(known: 16,353)')
# keep the classes depending on all six inputs, compute r(f)
def restrict5(f, i, b):                                                        # the 5-input truth table of f with x_i = b (Python ints)
    g = 0; k = 0
    for t in range(64):
        if ((t >> i) & 1) == b:
            g |= ((f >> t) & 1) << k; k += 1
    return g
jobs = []
for f in map(int, reps):
    rs = [(restrict5(f, i, 0), restrict5(f, i, 1)) for i in range(6)]
    if any(a == b for a, b in rs): continue                                    # does not depend on x_i
    jobs.append((f, max(max(d5[a], d5[b]) for a, b in rs)))
h = {}
for f, r in jobs: h[r] = h.get(r, 0) + 1
print('classes depending on all 6 inputs:', len(jobs), '| by r(f):', dict(sorted(h.items())))
with open('out/T07_6_jobs.txt', 'w') as fh:
    for f, r in sorted(jobs, key=lambda x: (x[1], x[0])): fh.write('%016x %d\n' % (f, r))
