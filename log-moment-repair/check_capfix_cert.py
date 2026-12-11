import json, os, sys
os.environ.update(L='7', B='4', NC='1', NH='1')
sys.path.insert(0, os.getcwd())
from capfix_domain import addresses, on_face
d = json.load(open('capfix-cert-L7-t5.json'))
Y = addresses(); n = len(Y)
face = sum(1 for x, s, z in Y if on_face(x, s, z))
print('addresses', n, 'face addresses', face, 'claimed capacity', d['capacity'])
for p, c in d['certs'].items():
    p = int(p); k, v = c['k'], c['v']; mod = p ** (k + v)
    mu = {tuple(int(t) for t in key.split(',')) if key else (): int(val) for key, val in c['mu'].items()}
    bad = 0
    for x, s, z in Y:
        w = 1 if on_face(x, s, z) else 0
        r = p ** k * w - sum(val for S, val in mu.items() if all(x[i] for i in S))
        if r % mod: bad += 1
    print(f'p={p}: p^k w - mu.A = 0 mod {mod} on all addresses: {bad == 0} (violations {bad}); max monomial degree {max(len(S) for S in mu)} ; gives face-count steps divisible by {p**v}')
