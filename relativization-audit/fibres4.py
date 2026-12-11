#!/usr/bin/env python3
"""k = 4, degree-2 moment fibres against exact circuit sizes (from chains.c).
size2: least number of B2 gates (255 = more than 6; by Knuth's table every 4-variable function needs at most 7).
size3: least number of gates when one gate may be an arbitrary function of three earlier nodes (255 = more than 5)."""
import itertools, collections
def load(pat):
    best = bytearray(b'\xff' * 32768)
    for p in range(12):
        b = open(pat % p, 'rb').read()
        for i in range(32768):
            if b[i] < best[i]: best[i] = b[i]
    return best
s2 = load('size2.%d.bin'); s3 = load('size3.%d.bin')
def size(tab, s):
    f = tab if not tab & 1 else tab ^ 0xFFFF
    return s[f >> 1]
print('B2 size histogram over all 65536 tables:', sorted(collections.Counter(size(t, s2) for t in range(65536)).items()))
print('with one fan-in-3 gate:', sorted(collections.Counter(size(t, s3) for t in range(65536)).items()))
assert all(size(t, s3) <= size(t, s2) or size(t, s2) == 255 for t in range(65536))
mons = [()] + [(i,) for i in range(4)] + list(itertools.combinations(range(4), 2))
for deg, M in ((1, mons[:5]), (2, mons)):
    fib = collections.defaultdict(list)
    for t in range(65536):
        mu = tuple(sum(1 for x in range(16) if (t >> x) & 1 and all((x >> i) & 1 for i in m)) for m in M)
        fib[mu].append(t)
    print(f'degree {deg}: {len(fib)} fibres; {sum(1 for v in fib.values() if len(v) == 1)} singletons')
    for cap in range(1, 7):
        missed = [mu for mu, v in fib.items() if min(size(t, s2) for t in v) > cap]
        if cap <= 5:
            hit3 = [mu for mu in missed if min(size(t, s3) for t in fib[mu]) <= cap]
            sing = [mu for mu in missed if len(fib[mu]) == 1]
            sing3 = [mu for mu in hit3 if len(fib[mu]) == 1]
            print(f'  cap {cap}: missed by B2: {len(missed)} fibres ({len(sing)} singletons); of these hit with one fan-in-3 gate at the same cap: {len(hit3)} ({len(sing3)} singletons); still missed: {len(missed) - len(hit3)}')
        else:
            print(f'  cap {cap}: missed by B2: {len(missed)} fibres ({sum(1 for mu in missed if len(fib[mu]) == 1)} singletons)')
# how much one fan-in-3 gate lowers the cheapest member of a fibre (B2 size above 6 is 7 by Knuth's table)
s2x = lambda t: 7 if size(t, s2) == 255 else size(t, s2)
for deg, M in ((1, mons[:5]), (2, mons)):
    fib = collections.defaultdict(list)
    for t in range(65536):
        fib[tuple(sum(1 for x in range(16) if (t >> x) & 1 and all((x >> i) & 1 for i in m)) for m in M)].append(t)
    gain = collections.Counter(); cheapest = collections.Counter()
    for v in fib.values():
        a = min(s2x(t) for t in v); b = min(size(t, s3) for t in v); gain[a - b] += 1; cheapest[(a, b)] += 1
    print(f'degree {deg}: fibres by (cheapest B2 member) - (cheapest member with one fan-in-3 gate): {sorted(gain.items())}')
    print(f'   fibres by cheapest B2 member: {sorted(collections.Counter(a for (a, b), n in cheapest.items() for _ in range(n)).items())}')
print('tables by B2 size minus one-fan-in-3-gate size:', sorted(collections.Counter(s2x(t) - size(t, s3) for t in range(65536)).items()))
