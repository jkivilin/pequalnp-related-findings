import sys
sys.path.insert(0, '/var/tmp/claude-1000/s/013314777500/scratchpad/rev364')
from check import *
mp.dps = 300
dG = mpf('0.2')
modes = {'mine': {}, 'exec': dict(r1s=mpf(1)/2, t1=mpf(1)/10, t3=mpf(1)/400, r2fac=mpf(40))}
for name, kw in modes.items():
    for q in (2, 3):
        row = []
        for k in range(70, 142, 4):
            m = maxL(k, q, dG, **kw)
            T1 = trivial_threshold(k, q, 1); T2 = trivial_threshold(k, q, 2)
            row.append((k, m, T1, T2))
        first1 = next((k for k, m, T1, T2 in row if m >= T1), None)
        first2 = next((k for k, m, T1, T2 in row if m >= T2), None)
        print(name, 'q', q, 'content at d=1 from 10^%s, d=2 from 10^%s' % (first1, first2))
        for k, m, T1, T2 in row:
            print('   10^%d  Lmax=%s  T1=%s  T2=%s' % (k, nstr(mpf(m), 4), T1, nstr(mpf(T2), 4)))
