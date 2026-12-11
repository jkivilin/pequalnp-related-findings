"""Exact isolation proofs.  For a table b0 on a domain, prove F(b0) = {b0} by a search tree in integers: the unknown
is the set of flipped addresses u; the moment equations are sum_z A[S,z] s_z u_z = 0 with s_z = +1 on zeros and -1 on
ones.  Root cases: 'address j is the first flipped one'.  Each node propagates interval bounds on every equation; it
branches only when nothing is forced.  The number of nodes is the size of the proof.  Integers only.
usage: cert.py walk-file.json t [max_examples] [node_cap]   (or orbits.json 2)"""
import sys, json, itertools, numpy as np
src = json.load(open(sys.argv[1])); t = int(sys.argv[2]); mx = int(sys.argv[3]) if len(sys.argv) > 3 else 5
cap = int(sys.argv[4]) if len(sys.argv) > 4 else 200000
if 'orbits' in src:
    pts = list(itertools.product((0, 1), repeat=4)); names = {''.join(map(str, x)): j for j, x in enumerate(pts)}
    tables = [[1 if j in {names[s] for s in o['representative']} else 0 for j in range(16)] for o in src['orbits']]
else:
    pts = [tuple(x) for x in src['points']]; tables = src['examples_b'][:mx]
n = len(pts); k = len(pts[0])
rows = sorted({S for x in pts for d in range(t + 1) for S in itertools.combinations([c for c in range(k) if x[c]], d)})
A = np.array([[1 if all(x[c] for c in S) else 0 for x in pts] for S in rows], dtype=np.int64)
class Cap(Exception): pass
def prove(b0):
    M = A * np.where(np.array(b0) == 1, -1, 1)[None, :]; Mp = np.maximum(M, 0); Mn = np.minimum(M, 0)
    nodes = [0]; depth = [0]
    def propagate(u):
        while True:
            unk = (u < 0); fixed = M @ (u == 1); lo = fixed + Mn @ unk; hi = fixed + Mp @ unk
            if (lo > 0).any() or (hi < 0).any(): return None
            # u_z = 1 impossible if some equation then has lo > 0 or hi < 0; u_z = 0 impossible likewise
            no1 = ((lo[:, None] - Mn + M > 0) | (hi[:, None] - Mp + M < 0)).any(axis=0) & unk
            no0 = ((lo[:, None] - Mn > 0) | (hi[:, None] - Mp < 0)).any(axis=0) & unk
            if (no1 & no0).any(): return None
            if not no1.any() and not no0.any(): return u
            u = u.copy(); u[no1] = 0; u[no0] = 1
    def rec(u, d):
        nodes[0] += 1; depth[0] = max(depth[0], d)
        if nodes[0] > cap: raise Cap()
        u = propagate(u)
        if u is None: return True
        unk = np.flatnonzero(u < 0)
        if len(unk) == 0: return False                     # another table in the fibre
        # branch on the unknown address that occurs in the most equations
        z = unk[np.argmax(np.abs(M[:, unk]).sum(axis=0))]
        for v in (1, 0):
            w = u.copy(); w[z] = v
            if not rec(w, d + 1): return False
        return True
    try:
        for j in range(n):
            u = -np.ones(n, dtype=np.int64); u[:j] = 0; u[j] = 1
            if not rec(u, 0): return 'NOT isolated', nodes[0], depth[0]
    except Cap: return 'node cap', nodes[0], depth[0]
    return 'isolated', nodes[0], depth[0]
print(f'{sys.argv[1]}: {n} addresses, {len(rows)} moments, degree {t}')
res = []
for b0 in tables:
    v, nd, dp = prove(b0); res.append((v, nd, dp))
    print(f'  ones {sum(b0)}: {v}; proof nodes {nd} (of which {n} are the root cases), branching depth {dp}', flush=True)
