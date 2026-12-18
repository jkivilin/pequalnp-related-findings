import sys
sys.path.insert(0, '/var/tmp/claude-1000/s/013314777500/scratchpad/rev364')
from check import *
mp.dps = 300
dG = mpf('0.2')
for (k, q, L) in ((100, 3, 10**6), (100, 2, 2 * 10**6), (80, 3, 3000)):
    R = feasible(k, q, L, dG)
    print(f'b=10^{k} q={q} L={L}: feasible={R is not None}')
    if R:
        ok1, c1 = DelocNum(R['b'], L, R['mu'], R['eps0'], R['K'], R['r1'], R['r2'], R['t1'], R['t3'])
        ok2, c2, info = GbNum(R['b'], q, L, R['gap'], R['mu'], R['eps0'], R['K'], R['beta'], R['h0'], R['t0'], R['dF'])
        print('  DelocNum', ok1, ' GbNum', ok2, ' budget', nstr(R['budget'], 12), '<= 1/2')
        print('  gap=b^-3/4 r1^2=1 t1=t3=t0=b^-1/3 r2^2=ln(1000 b) eps0^2 r2^2=1/400')
        print('  mu', nstr(R['mu'], 6), ' eps0', nstr(R['eps0'], 6), ' K/b', nstr(mpf(R['K']) / R['b'], 8))
        print('  q*beta/pi', nstr(R['f'], 4), ' h0^2', nstr(R['h0'] ** 2, 6), ' dF', nstr(R['dF'], 8), ' delocBound', nstr(R['dB'], 8))
        print('  D: lhs/b', nstr(info[0], 8), ' rhs/b', nstr(info[1], 8), '  P', nstr(info[2], 8))
        print('  RHS floor d=1 (S>=b^2):', trivial_threshold(k, q, 1))
