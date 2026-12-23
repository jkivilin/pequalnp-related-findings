#!/usr/bin/env python3
"""SP465: the DP templates T12, T04, T07, T01 / T02 (4 inputs), T05, T06, T11 on the exact tables of all 4-input functions.
Memory: arrays of 65,536 small integers only. Appends rows to out/ledger.jsonl and prints a summary. Run under fate."""
import numpy as np, json, itertools, math, time, sys
D4 = np.load('out/depth4.npy'); M4 = np.load('out/mdepth4.npy'); D3 = np.load('out/depth3.npy'); D2 = np.load('out/depth2.npy')
L4 = np.load('out/fsize4.npy')
n = 4; R = 16; FULL = 0xFFFF
def tt(fn, k): return sum(fn(*[(t >> i) & 1 for i in range(k)]) << t for t in range(1 << k))
rows = []
def led(tid, inst, status, ev, origin):
    rows.append(dict(id='%s-%04d' % (tid, sum(1 for r in rows if r['template'] == tid) + 1), template=tid, origin=origin, instance=inst,
                     status=status, evidence=ev, engine='E-DP4', date=time.strftime('%Y-%m-%d', time.gmtime())))
def depends_all(f, k):
    for i in range(k):
        if all(((f >> t) & 1) == ((f >> (t ^ (1 << i))) & 1) for t in range(1 << k)): return False
    return True
# anchors of the tables
assert D4[tt(lambda a, b, c, d: a ^ b ^ c ^ d, 4)] == 4 and D4[tt(lambda a, b, c, d: int(a + b + c + d in (2, 4)), 4)] == 5 and L4[tt(lambda a, b, c, d: a ^ b ^ c ^ d, 4)] == 16
out = {}
# T12 sanity: depth invariant under complement, input negation, variable swap
perm = lambda f, p: sum(((f >> t) & 1) << sum(((t >> i) & 1) << p[i] for i in range(4)) for t in range(16))
neg0 = lambda f: sum(((f >> t) & 1) << (t ^ 1) for t in range(16))
bad = sum(1 for f in range(65536) if not (D4[f] == D4[f ^ FULL] == D4[neg0(f)] == D4[perm(f, (1, 0, 2, 3))] == D4[perm(f, (1, 2, 3, 0))]))
out['T12'] = 'failures %d of 65536' % bad
led('T12', 'all 4-input functions: depth invariant under complement, negating x1, swapping x1 x2, rotating variables', 'holds' if bad == 0 else 'FAILS', out['T12'], 'ours (sanity)')
# T04: D(f) - ceil(log2 L(f))
gap = {}
for f in range(65536):
    if L4[f] >= 1:
        g = int(D4[f]) - math.ceil(math.log2(int(L4[f])))
        gap[g] = gap.get(g, 0) + 1
out['T04'] = 'histogram of D - ceil(log2 L) over non-constant 4-input functions: %s' % dict(sorted(gap.items()))
mx = max(gap)
ex = [f for f in range(65536) if L4[f] >= 1 and int(D4[f]) - math.ceil(math.log2(int(L4[f]))) == mx][:3]
led('T04', 'max over 4-input f of D(f) - ceil(log2 L(f))', 'holds' if mx <= 1 else 'FAILS', out['T04'] + '; examples at max: ' + ' '.join('%04x(D=%d,L=%d)' % (f, D4[f], L4[f]) for f in ex), 'ours: conjecture "D(f) <= ceil(log2 L(f)) + 1 for 4 inputs"')
# T07: monotone depth = De Morgan depth for monotone functions
mono = [f for f in range(65536) if M4[f] < 255]
diff = [(f, int(M4[f]), int(D4[f])) for f in mono if M4[f] != D4[f]]
out['T07'] = 'monotone functions %d; with monotone depth > De Morgan depth: %d %s' % (len(mono), len(diff), ['%04x m%d d%d' % x for x in diff[:6]])
led('T07', 'all monotone functions of 4 inputs: monotone depth = De Morgan depth', 'holds' if not diff else 'FAILS', out['T07'], 'ours: "negations never help the depth of a monotone function" (small-n form)')
# T01 / T02: f(g1(x1,x2), g2(x3,x4)), f, g1, g2 two-input functions depending on both inputs
two = [F for F in range(16) if depends_all(F, 2)]
d2 = lambda F: int(D2[F])
cnt = 0; fails = []
for F in two:
    for G1 in two:
        for G2 in two:
            g1 = lambda a, b: (G1 >> (a | (b << 1))) & 1; g2 = lambda a, b: (G2 >> (a | (b << 1))) & 1
            comp = tt(lambda a, b, c, d: (F >> (g1(a, b) | (g2(c, d) << 1))) & 1, 4)
            want = d2(F) + max(d2(G1), d2(G2)); got = int(D4[comp]); cnt += 1
            if got != want: fails.append((F, G1, G2, want, got))
out['T02'] = '2-input f, g1, g2 (all depending on both inputs): %d triples; D(f(g1,g2)) != D(f) + max(D(g1), D(g2)) in %d' % (cnt, len(fails))
for (F, G1, G2, w, g) in fails[:400]:
    led('T02', dict(f='%x' % F, g1='%x' % G1, g2='%x' % G2, sum=w, depth=g), 'FAILS', 'depth table', 'ours: mixed-inner additivity')
led('T02', 'summary over %d triples' % cnt, 'holds' if not fails else 'FAILS', out['T02'], 'ours: mixed-inner additivity')
same = [x for x in fails if x[1] == x[2]]
out['T01'] = 'equal inner functions (block composition 2 o 2): %d pairs, failures %d' % (len(two) ** 2, len(same))
led('T01', 'all 2 o 2 block compositions (100 pairs)', 'holds' if not same else 'FAILS', out['T01'], 'literature: KRW conjecture, exact small-case form')
# T05 / T06: f on x1..x3 combined with a fresh variable x4
h5 = {}; h6 = {}; h6o = {}
for f in range(256):
    if not depends_all(f, 3): continue
    F = lambda a, b, c: (f >> (a | (b << 1) | (c << 2))) & 1
    dx = int(D4[tt(lambda a, b, c, d: F(a, b, c) ^ d, 4)]) - int(D3[f]); h5[dx] = h5.get(dx, 0) + 1
    da = int(D4[tt(lambda a, b, c, d: F(a, b, c) & d, 4)]) - int(D3[f]); h6[da] = h6.get(da, 0) + 1
    do = int(D4[tt(lambda a, b, c, d: F(a, b, c) | d, 4)]) - int(D3[f]); h6o[do] = h6o.get(do, 0) + 1
out['T05'] = 'D(f XOR y) - D(f) over the 3-input f depending on all inputs: %s' % dict(sorted(h5.items()))
out['T06'] = 'D(f AND y) - D(f): %s ; D(f OR y) - D(f): %s' % (dict(sorted(h6.items())), dict(sorted(h6o.items())))
led('T05', 'all 3-input f depending on all inputs: D(f XOR y) = D(f) + 2', 'holds' if set(h5) == {2} else 'FAILS', out['T05'], 'literature-shaped: XOR-KRW at its smallest; statement ours')
led('T06', 'all 3-input f depending on all inputs: D(f AND y) = D(f) + 1 and D(f OR y) = D(f) + 1', 'holds' if set(h6) == {1} and set(h6o) == {1} else 'FAILS', out['T06'], 'ours')
# T11: symmetric functions on 4 inputs: depth against number of value changes
sym = {}
for v in range(32):
    f = tt(lambda a, b, c, d: (v >> (a + b + c + d)) & 1, 4)
    vec = ''.join(str((v >> w) & 1) for w in range(5)); ch = sum(vec[i] != vec[i + 1] for i in range(4))
    sym.setdefault(ch, set()).add(int(D4[f]))
out['T11'] = 'symmetric 4-input functions: depths by number of value changes: %s' % {k: sorted(s) for k, s in sorted(sym.items())}
led('T11', 'symmetric 4-input functions: depth is a function of the number of value changes', 'holds' if all(len(s) == 1 for s in sym.values()) else 'FAILS', out['T11'], 'ours: pattern guess from sp425 / sp428')
with open('out/ledger.jsonl', 'a') as fh:
    for r in rows: fh.write(json.dumps(r) + '\n')
for k in ('T12', 'T04', 'T07', 'T01', 'T02', 'T05', 'T06', 'T11'): print(k, '|', out[k])
print('ledger rows written:', len(rows))
