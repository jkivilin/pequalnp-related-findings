import json, os, sys
os.environ['L'] = '7'
sys.path.insert(0, os.getcwd())
from caseb_domain import addresses, K
d = json.load(open(sys.argv[1])); g = d['g']; row = d['row']
mu = {tuple(int(c) for c in k.split(',')) if k else (): v for k, v in d['mu'].items()}
bad = 0; vals = set(); n = 0
for x, side, z in addresses():
    w = 1 if side == 0 and all(x[c] for c in row) else 0
    s = sum(v for S, v in mu.items() if all(x[c] for c in S))
    if (w - s) % g: bad += 1
    vals.add((w - s) // g); n += 1
print('addresses', n, 'violations', bad, 'v values', sorted(vals)[:8], 'g', g, 'max mon degree', max(len(S) for S in mu))
