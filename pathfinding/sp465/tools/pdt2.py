#!/usr/bin/env python3
"""SP465 engine E-PC1: exact size (number of leaves) and depth of the smallest decision tree, with ordinary or PARITY queries, that
solves the falsified-clause search problem of a small unsatisfiable CNF. Parity decision trees for this search problem correspond to
tree-like refutations in resolution over parities, ordinary ones to tree-like resolution (cited correspondence, not re-proved here).
Own code, pure Python. A state is the set of assignments still possible, an affine subspace of F_2^n (a subcube in ordinary mode), stored as
a bitmask over the 2^n points. Leaf: some clause is falsified by every point of the state. Otherwise split by a query that is not
constant on the state (a linear form in parity mode, a variable in ordinary mode) and recurse.
MEMORY: one dictionary entry per reachable state. Affine subspaces of F_2^n: n = 6: 26,387; n = 7: 387,987; n = 8: 7,866,259.
Run under fate with a cap (2 GB for n <= 7).
Usage: pdt2.py FORMULA MODE   (also chain:K and lift:GADGET:BASE with GADGET in xor, and, or, maj, ind, ip, xor3)
Usage (old): pdt.py FORMULA MODE     FORMULA: complete:N | php:P:H | tseitin:GRAPH[:CHARGEVERTEX] (GRAPH in K3, K4, C4, C5, C6, prism, K33 minus? see code) | xorphp...
       MODE: parity | ordinary"""
import sys, itertools, json, time
sys.setrecursionlimit(100000)
def formula(spec):
    p = spec.split(':')
    if p[0] == 'complete':
        n = int(p[1]); return n, [[(i, (t >> i) & 1) for i in range(n)] for t in range(1 << n)]      # clause = list of (var, value that falsifies it)
    if p[0] == 'php':
        P, H = int(p[1]), int(p[2]); v = lambda i, j: i * H + j; n = P * H; cls = []
        for i in range(P): cls.append([(v(i, j), 0) for j in range(H)])                               # pigeon i sits somewhere: falsified when all 0
        for j in range(H):
            for i in range(P):
                for k in range(i + 1, P): cls.append([(v(i, j), 1), (v(k, j), 1)])                    # falsified when both 1
        return n, cls
    if p[0] == 'tseitin':
        G = {'K3': (3, [(0, 1), (0, 2), (1, 2)]), 'K4': (4, [(a, b) for a in range(4) for b in range(a + 1, 4)]),
             'C4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]), 'C5': (5, [(i, (i + 1) % 5) for i in range(5)]), 'C6': (6, [(i, (i + 1) % 6) for i in range(6)]),
             'C7': (7, [(i, (i + 1) % 7) for i in range(7)]),
             'K4-e': (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]), 'W4': (5, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (4, 1), (4, 2)]),
             'theta': (5, [(0, 1), (1, 2), (0, 3), (3, 2), (0, 4), (4, 2)]), 'K23': (5, [(a, b) for a in (0, 1) for b in (2, 3, 4)]),
             'C8': (8, [(i, (i + 1) % 8) for i in range(8)]), 'K24': (6, [(a, b) for a in (0, 1) for b in (2, 3, 4, 5)]),
             'wheel4': (5, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3)]),
             'K5-2e': (5, [(a, b) for a in range(5) for b in range(a + 1, 5) if (a, b) not in ((0, 1), (2, 3))]),
             'prism': (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]), 'K33': (6, [(a, b) for a in (0, 1, 2) for b in (3, 4, 5)])}[p[1]]
        nv, edges = G; n = len(edges); cls = []
        for v in range(nv):
            inc = [e for e in range(n) if v in edges[e]]; charge = 1 if v == 0 else 0
            for bits in itertools.product((0, 1), repeat=len(inc)):
                if sum(bits) % 2 != charge: cls.append([(e, b) for e, b in zip(inc, bits)])           # this local assignment violates the vertex: one clause
        return n, cls
    if p[0] == 'chain':
        k = int(p[1]); return k, [[(0, 0)]] + [[(i, 1), (i + 1, 0)] for i in range(k - 1)] + [[(k - 1, 1)]]   # x1; x_i -> x_(i+1); not x_k
    if p[0] == 'lift':
        # lift:GADGET:BASE...  every base variable is replaced by a gadget on a block of fresh bits; a base clause falsified by the local
        # assignment b becomes one clause for every choice of block contents whose gadget values equal b
        gname = p[1]; nb, base = formula(':'.join(p[2:]))
        GAD = {'xor': (2, lambda x: x[0] ^ x[1]), 'and': (2, lambda x: x[0] & x[1]), 'or': (2, lambda x: x[0] | x[1]),
               'maj': (3, lambda x: int(x[0] + x[1] + x[2] >= 2)), 'ind': (3, lambda x: x[1] if x[0] == 0 else x[2]),
               'ip': (4, lambda x: (x[0] & x[1]) ^ (x[2] & x[3])), 'xor3': (3, lambda x: x[0] ^ x[1] ^ x[2])}
        m, g = GAD[gname]; cls = []
        for c in base:
            vs = [v for v, b in c]
            opts = [[bits for bits in itertools.product((0, 1), repeat=m) if g(bits) == b] for v, b in c]
            for combo in itertools.product(*opts):
                cls.append([(v * m + j, bits[j]) for v, bits in zip(vs, combo) for j in range(m)])
        return nb * m, cls
    raise SystemExit('unknown formula')
def main():
    spec, mode = sys.argv[1], sys.argv[2]
    n, cls = formula(spec); R = 1 << n; FULL = (1 << R) - 1
    if mode == 'dump':
        # for the C engine: "n C" then one hexadecimal 2^n-bit number per clause (the set of assignments falsifying it)
        print(n, len(cls))
        for c in cls:
            m = 0
            for t in range(1 << n):
                if all(((t >> v) & 1) == b for v, b in c): m |= 1 << t
            print('%x' % m)
        return
    assert n <= 8
    pts = range(R)
    fals = []
    for c in cls:
        m = 0
        for t in pts:
            if all(((t >> v) & 1) == b for v, b in c): m |= 1 << t
        fals.append(m)
    assert all(any((m >> t) & 1 for m in fals) for t in pts), 'formula is satisfiable'
    if mode == 'parity': forms = range(1, R)
    else: forms = [1 << i for i in range(n)]
    H = []
    for l in forms:
        m = 0
        for t in pts:
            if bin(t & l).count('1') % 2 == 0: m |= 1 << t
        H.append(m)
    memo = {}
    def solve(A):
        r = memo.get(A)
        if r is not None: return r
        for m in fals:
            if A & ~m == 0: memo[A] = (1, 0); return memo[A]
        best_s = best_d = 1 << 30; seen = set()
        for h in H:
            a0 = A & h
            if a0 == 0 or a0 == A or a0 in seen: continue
            a1 = A ^ a0; seen.add(a0); seen.add(a1)
            s0, d0 = solve(a0); s1, d1 = solve(a1)
            if s0 + s1 < best_s: best_s = s0 + s1
            if max(d0, d1) + 1 < best_d: best_d = max(d0, d1) + 1
        memo[A] = (best_s, best_d); return memo[A]
    t0 = time.time(); s, d = solve(FULL)
    print(json.dumps(dict(formula=spec, mode=mode, n=n, clauses=len(cls), leaves=s, depth=d, states=len(memo), sec=round(time.time() - t0, 1))))
main()
