#!/usr/bin/env python3
"""SP465 T05c: does an XOR-decomposition explain exactly the classes where D(f XOR y) = D(f)?
Hypothesis H: for a 4-input f (depending on all inputs, not a parity), D(f XOR y) = D(f) iff there are a variable x_i and a
function h not depending on x_i with  max(D(f XOR h), D(h XOR y)) + 2 <= D(f)   (then f XOR y = (f XOR h) XOR (h XOR y)).
D(h XOR y) for h on three variables is read from the 4-input table by putting y in the slot of x_i.
Memory: the 65,536-byte depth table and small lists. Run under fate."""
import numpy as np, re
D4 = np.load('out/depth4.npy')
var = [sum(1 << t for t in range(16) if (t >> i) & 1) for i in range(4)]
indep = {i: [h for h in range(65536) if all(((h >> t) & 1) == ((h >> (t ^ (1 << i))) & 1) for t in range(16))] for i in range(4)}
res = {}
for line in open('out/T05d.log'):
    m = re.match(r'([0-9a-f]{4}) orbit (\d+) D\(f\)=(\d)  f XOR y at depth \d: (\w+)', line)
    if m: res[int(m.group(1), 16)] = (int(m.group(2)), int(m.group(3)), m.group(4))
tab = {('SAT', True): 0, ('SAT', False): 0, ('UNSAT', True): 0, ('UNSAT', False): 0}
for f, (orb, d, r) in sorted(res.items()):
    wit = None
    for i in range(4):
        for h in indep[i]:
            if max(int(D4[f ^ h]), int(D4[h ^ var[i]])) + 2 <= d: wit = (i, h); break
        if wit: break
    tab[(r, wit is not None)] += 1
    if r == 'SAT' or wit:
        print('%04x orbit %d D=%d solver:%s decomposition:%s' % (f, orb, d, r, ('x%d-free h=%04x, D(f^h)=%d, D(h^y)=%d' % (wit[0] + 1, wit[1], D4[f ^ wit[1]], D4[wit[1] ^ var[wit[0]]])) if wit else 'none'))
print('classes:', len(res), '| (solver answer, decomposition exists) counts:', {str(k): v for k, v in tab.items()})
