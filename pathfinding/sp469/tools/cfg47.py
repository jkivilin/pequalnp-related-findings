#!/usr/bin/env python3
"""SP469: search for a symmetric configuration 47_7 with a prescribed automorphism of prime order p, by SAT (PySAT; self-contained).
The automorphism acts on points with FP fixed points and (47 - FP) / p cycles, and on blocks with FB fixed blocks and (47 - FB) / p cycles. Incidence is invariant: I[s(x), t(B)] = I[x, B].
One Boolean variable per orbit of (point, block) pairs. Constraints: every block has exactly 7 points, every point lies on exactly 7 blocks (implied by the others; added for propagation),
two blocks share at most one point (for every pair of blocks and every pair of points, not all four incidences).
A SAT answer is decoded to 47 blocks and re-checked by plain counting, and printed. usage: cfg47.py P FP FB     (limit the time with timeout(1); environment: CFG_V, CFG_K, SOLVER)"""
import sys, time, os
T0 = time.time()
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
V = int(os.environ.get('CFG_V', '47'))      # 47 for the task; 48 for the control (cyclic configurations exist there)
K = int(os.environ.get('CFG_K', '7'))
def perm(p, f):                         # fixed points 0..f-1, then cycles of length p
    s = list(range(V)); i = f
    while i < V:
        for j in range(p): s[i + j] = i + (j + 1) % p
        i += p
    return s
def main():
    p, fp, fb = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    assert (V - fp) % p == 0 and (V - fb) % p == 0
    s, t = perm(p, fp), perm(p, fb)
    var = {}; nv = 0
    for x in range(V):
        for b in range(V):
            if (x, b) in var: continue
            nv += 1; y, c = x, b
            for _ in range(p): var[(y, c)] = nv; y, c = s[y], t[c]
    cl = []; top = nv
    def exactly7(lits):
        nonlocal top
        # a variable may repeat in a fixed block or at a fixed point (an orbit lying inside it): the count is over incidences, so repeated literals are kept
        e = CardEnc.equals(lits=list(range(top + 1, top + len(lits) + 1)), bound=K, top_id=top + len(lits), encoding=EncType.seqcounter)
        for i, l in enumerate(lits): cl.append([-(top + 1 + i), l]); cl.append([top + 1 + i, -l])
        cl.extend(e.clauses); top = max(top + len(lits), e.nv)
    brep = [b for b in range(V) if all(b <= c for c in orbit(b, t, p))]
    prep = [x for x in range(V) if all(x <= y for y in orbit(x, s, p))]
    for b in brep: exactly7([var[(x, b)] for x in range(V)])
    for x in prep: exactly7([var[(x, b)] for b in range(V)])
    seen = set()
    for b in brep:
        for c in range(V):
            if c == b: continue
            for x in range(V):
                for y in range(x + 1, V):
                    k = tuple(sorted({var[(x, b)], var[(y, b)], var[(x, c)], var[(y, c)]}))
                    if k not in seen: seen.add(k); cl.append([-v for v in k])
    print('p=%d fp=%d fb=%d V=%d vars=%d clauses=%d encoded in %.1f s' % (p, fp, fb, V, nv, len(cl), time.time() - T0), flush=True)
    t0 = time.time(); sol = Solver(name=os.environ.get('SOLVER', 'cadical153'), bootstrap_with=cl)
    res = [sol.solve()]
    dt = time.time() - t0
    if not res[0]: print('p=%d fp=%d fb=%d vars=%d clauses=%d UNSAT %.1f s' % (p, fp, fb, nv, len(cl), dt)); return
    m = set(l for l in sol.get_model() if 0 < l <= nv)
    B = [[x for x in range(V) if var[(x, b)] in m] for b in range(V)]
    ok = all(len(b) == K for b in B) and all(len(set(B[i]) & set(B[j])) <= 1 for i in range(V) for j in range(i + 1, V))
    print('p=%d fp=%d fb=%d vars=%d clauses=%d SAT %.1f s recheck=%s' % (p, fp, fb, nv, len(cl), dt, ok)); print('BLOCKS', B)
def orbit(a, perm_, p):
    o = [a]
    for _ in range(p - 1): o.append(perm_[o[-1]])
    return o
if __name__ == '__main__': main()
