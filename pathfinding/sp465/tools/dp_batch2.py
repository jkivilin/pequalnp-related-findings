#!/usr/bin/env python3
"""SP465 batch 2 on the exact tables (4-input depth; 3-input size-at-depth by a small closure). Memory: arrays of at most 65,536
small integers; the 3-input closure handles 256 functions. Appends rows to out/ledger.jsonl. Run under fate."""
import numpy as np, json, time, math
D4 = np.load('out/depth4.npy'); D3 = np.load('out/depth3.npy'); M4 = np.load('out/mdepth4.npy')
def tt(fn, k): return sum(fn(*[(t >> i) & 1 for i in range(k)]) << t for t in range(1 << k))
rows = []
def led(tid, origin, inst, status, ev):
    rows.append(dict(id='%s-%04d' % (tid, sum(1 for r in rows if r['template'] == tid) + 1), template=tid, origin=origin, instance=inst, status=status,
                     evidence=ev, engine='E-DP4', date=time.strftime('%Y-%m-%d', time.gmtime())))
def depends_all(f, k):
    return all(any(((f >> t) & 1) != ((f >> (t ^ (1 << i))) & 1) for t in range(1 << k)) for i in range(k))
# engine controls (from the coordinator's checks)
h = {int(k): int(v) for k, v in zip(*np.unique(D4, return_counts=True))}
ok = sum(h.values()) == 65536 and h[0] == 10 and h[1] == 48 and h[5] == 96 and int((M4 < 255).sum()) == 168
led('CTL', 'engine control', 'depth table of 4 inputs: sum 65536; depth 0: 10; depth 1: 48; depth 5: 96 (Knuth 7.1.2 exercise 20, per literature check); 168 monotone functions (Dedekind number)', 'holds' if ok else 'FAILS', str(h))
# T11b: symmetric 4-input functions: depth determined by the multiset of run lengths of the value vector (up to reversal)?
runs = {}
for v in range(32):
    vec = ''.join(str((v >> w) & 1) for w in range(5)); f = tt(lambda a, b, c, d: (v >> (a + b + c + d)) & 1, 4)
    r = []; c = 1
    for i in range(1, 5):
        if vec[i] == vec[i - 1]: c += 1
        else: r.append(c); c = 1
    r.append(c)
    key_ms = tuple(sorted(r)); key_seq = min(tuple(r), tuple(reversed(r)))
    runs.setdefault(('multiset', key_ms), set()).add(int(D4[f])); runs.setdefault(('sequence', key_seq), set()).add(int(D4[f]))
bad_ms = {k[1]: sorted(s) for k, s in runs.items() if k[0] == 'multiset' and len(s) > 1}
bad_seq = {k[1]: sorted(s) for k, s in runs.items() if k[0] == 'sequence' and len(s) > 1}
led('T11b', 'ours', 'symmetric 4-input functions: depth determined by the MULTISET of run lengths of the value vector', 'holds' if not bad_ms else 'FAILS', 'ambiguous multisets: %s' % bad_ms)
led('T11c', 'ours', 'symmetric 4-input functions: depth determined by the SEQUENCE of run lengths up to reversal', 'holds' if not bad_seq else 'FAILS', 'ambiguous sequences: %s' % bad_seq)
# T13: Shannon expansion: D(f) - min over variables of max(D(f|x=0), D(f|x=1)) for 4-input f depending on all inputs
def restrict(f, i, b):
    g = 0
    for t in range(16):
        s = (t & ~(1 << i)) | (b << i)
        g |= ((f >> s) & 1) << t
    return g
hist = {}
for f in range(65536):
    if not depends_all(f, 4): continue
    m = min(max(int(D4[restrict(f, i, 0)]), int(D4[restrict(f, i, 1)])) for i in range(4))
    hist[int(D4[f]) - m] = hist.get(int(D4[f]) - m, 0) + 1
led('T13', 'ours', '4-input f depending on all inputs: D(f) >= 1 + min_i max(D(f|x_i=0), D(f|x_i=1))', 'holds' if min(hist) >= 1 else 'FAILS', 'histogram of D(f) - min_i max(...): %s' % dict(sorted(hist.items())))
# T05b: D(f XOR y) >= D(f) + 1 unless f is a parity (3-input f depending on all inputs)
par = {tt(lambda a, b, c: a ^ b ^ c, 3), tt(lambda a, b, c: 1 ^ a ^ b ^ c, 3)}
ex = []
for f in range(256):
    if not depends_all(f, 3): continue
    F = lambda a, b, c: (f >> (a | (b << 1) | (c << 2))) & 1
    if int(D4[tt(lambda a, b, c, d: F(a, b, c) ^ d, 4)]) - int(D3[f]) < 1 and f not in par: ex.append('%02x' % f)
led('T05b', 'ours', '3-input f depending on all inputs and not a parity: D(f XOR y) >= D(f) + 1', 'holds' if not ex else 'FAILS', 'exceptions: %s' % ex)
# T06b: D(f AND y) = D(f) + 1 iff f is depth-saturated (least number of literal leaves at depth D(f) equals 2^D(f)); 3-input f
INF = 99
S = np.full((6, 256), INF, dtype=np.int64)          # S[d][f] = least literal leaves of a formula of depth <= d
var = [tt(lambda a, b, c, i=i: (a, b, c)[i], 3) for i in range(3)]
for v in var: S[0][v] = 1; S[0][v ^ 255] = 1
S[0][0] = 0; S[0][255] = 0
for d in range(1, 6):
    S[d] = S[d - 1].copy()
    idx = [f for f in range(256) if S[d - 1][f] < INF]
    for a in idx:
        for b in idx:
            s = S[d - 1][a] + S[d - 1][b]
            if s < S[d][a & b]: S[d][a & b] = s
            if s < S[d][a | b]: S[d][a | b] = s
cm = {(True, True): 0, (True, False): 0, (False, True): 0, (False, False): 0}
for f in range(256):
    if not depends_all(f, 3): continue
    F = lambda a, b, c: (f >> (a | (b << 1) | (c << 2))) & 1
    d = int(D3[f]); sat = int(S[d][f]) == (1 << d)
    plus1 = int(D4[tt(lambda a, b, c, y: F(a, b, c) & y, 4)]) - d == 1
    cm[(sat, plus1)] += 1
led('T06b', 'ours', '3-input f depending on all inputs: D(f AND y) = D(f) + 1 iff f is depth-saturated', 'holds' if cm[(True, False)] == 0 and cm[(False, True)] == 0 else 'FAILS',
    'counts (saturated, plus-one): %s' % {str(k): v for k, v in cm.items()})
with open('out/ledger.jsonl', 'a') as fh:
    for r in rows: fh.write(json.dumps(r) + '\n')
for r in rows: print(r['template'], '|', r['status'], '|', r['evidence'][:260])
