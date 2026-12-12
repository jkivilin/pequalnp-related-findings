#!/usr/bin/env python3
"""Project 205 (post 20348628): exact checks for the decoder z = pi(a b) and the counting steps.

V1  Affine sections over GF(2^5) and GF(2^6): for affine subspaces S of F_2^(2m) of codimension t and M with M + 2t <= m
    (all affine hyperplanes; sampled codimension 2 and 3): the number of attainable b is >= 2^(m-t); the number of bad
    attainable b is <= (2^M - 1) 2^t; a good b exists, and on its fibre a -> pi(a b) is onto F_2^M (an affine map, so an
    affine section exists).  Projections: the low M bits and random surjections.  Control: M + 2t = m + 1.
V2  Up-sets and antichains on random implication systems: the number of distinct c is <= (2J+1)^width; for an antichain
    of influential components with successors set to 1 and the rest to 0, every antichain assignment is legal, the
    matrix A has nonzero columns, row weight <= 2 and rank >= (number of columns)/2.
V3  The union bound for H: the exponent 2J log2(2J+1) + 2mu - 8u^2 for a range of M; a toy Monte Carlo of the rank event.
"""
import itertools, random
from math import log2, ceil, sqrt, comb
import numpy as np
random.seed(205); np.random.seed(205)

def field(m):
    def mm(a, b, mod):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> m: a ^= mod
        return r
    for low in range(1, 1 << m, 2):
        mod = (1 << m) | low; y = 2; ok = True
        for i in range(1, m + 1):
            y = mm(y, y, mod)
            if i < m and m % i == 0 and y == 2: ok = False; break
        if ok and y == 2: break
    T = np.array([[mm(a, b, mod) for b in range(1 << m)] for a in range(1 << m)], dtype=np.int64)
    assert all(len(set(T[a])) == (1 << m) for a in range(1, 1 << m))
    return T
def rank2(rows):
    basis = []
    for v in rows:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)
PC = np.array([bin(x).count("1") & 1 for x in range(1 << 12)], dtype=np.int64)

print("V1")
for m in (5, 6):
    MUL = field(m); n2 = 2 * m; pts = np.arange(1 << n2); A_ = pts & ((1 << m) - 1); B_ = pts >> m; PR = MUL[A_, B_]
    def run(eqs, consts, t, Ms, pis, expect_ok=True):
        keep = np.ones(1 << n2, dtype=bool)
        for e_, c_ in zip(eqs, consts): keep &= (PC[pts & e_] == c_)
        a = A_[keep]; b = B_[keep]; pr = PR[keep]; attain = np.unique(b); assert len(attain) >= 1 << (m - t)
        res = []
        for M, pi in zip(Ms, pis):
            z = np.zeros(len(pr), dtype=np.int64)
            for i, row in enumerate(pi): z |= PC[pr & row] << i
            mask = np.zeros(1 << m, dtype=np.int64); np.bitwise_or.at(mask, b, np.int64(1) << z)
            full = (np.int64(1) << (1 << M)) - 1; bad = int((mask[attain] != full).sum()); good = len(attain) - bad
            if expect_ok: assert bad <= ((1 << M) - 1) << t and good >= 1
            res.append(good >= 1)
        return res
    def pis_for(M): return [[1 << i for i in range(M)]] + [None]
    def rand_pi(M):
        while True:
            rows = [random.randrange(1, 1 << m) for _ in range(M)]
            if rank2(list(rows)) == M: return rows
    cnt = 0
    # all affine hyperplanes
    Ms = [M for M in range(1, m - 1) if M + 2 <= m]
    for e_ in range(1, 1 << n2):
        for c_ in (0, 1):
            run([e_], [c_], 1, Ms + Ms, [[1 << i for i in range(M)] for M in Ms] + [rand_pi(M) for M in Ms]); cnt += 1
    line = f"  GF(2^{m}): all {cnt} affine hyperplanes, M = 1..{m - 2}, low-bit and random projections: a good b always exists; bad b <= (2^M - 1) 2^t"
    for t in (2, 3):
        Ms = [M for M in range(1, m) if M + 2 * t <= m]
        if not Ms: continue
        c2 = 0
        while c2 < 4000:
            eqs = [random.randrange(1, 1 << n2) for _ in range(t)]
            if rank2(list(eqs)) < t: continue
            run(eqs, [random.randint(0, 1) for _ in range(t)], t, Ms + Ms, [[1 << i for i in range(M)] for M in Ms] + [rand_pi(M) for M in Ms]); c2 += 1
        line += f"; 4000 random subspaces of codimension {t}, M <= {max(Ms)}: same"
    print(line)
    # control: M + 2t = m + 1 (the count no longer guarantees a good b)
    fails = 0; tried = 0
    for t in (1, 2):
        M = m + 1 - 2 * t
        if M < 1 or M > m: continue
        for _ in range(3000):
            eqs = [random.randrange(1, 1 << n2) for _ in range(t)]
            if rank2(list(eqs)) < t: continue
            ok = run(eqs, [random.randint(0, 1) for _ in range(t)], t, [M], [[1 << i for i in range(M)]], expect_ok=False)[0]; tried += 1; fails += not ok
    # the structured worst case: S = {a in V} x F with V of codimension t
    print(f"  control, M + 2t = m + 1: no good b in {fails} of {tried} random subspaces (the counting bound is then not below the attainable count; random subspaces rarely fail)")

print("V2")
cases = 0; maxratio = 0.0
for trial in range(400):
    J = random.randint(3, 6); S = random.randint(3, 7); nodes = 2 * J + S                 # regions 0..2J-1 (pair j = (2j, 2j+1)), segments after
    edges = set()
    for _ in range(random.randint(2, 12)):
        R = random.randrange(2 * J); Sg = 2 * J + random.randrange(S)
        edges.add((R, Sg) if random.random() < 0.5 else (Sg, R))                          # (u, v): bit u <= bit v
    differing = [j for j in range(J) if random.random() < 0.8]
    legal = [x for x in range(1 << nodes) if all(not ((x >> u) & 1) or ((x >> v) & 1) for u, v in edges)]
    cs = {tuple(((x >> (2 * j)) ^ (x >> (2 * j + 1))) & 1 if j in differing else 0 for j in range(J)) for x in legal}
    # reachability, components
    reach = [[i == j for j in range(nodes)] for i in range(nodes)]
    for u, v in edges: reach[u][v] = True
    for k_ in range(nodes):
        for i in range(nodes):
            if reach[i][k_]:
                for j in range(nodes):
                    if reach[k_][j]: reach[i][j] = True
    comp = {}
    for i in range(nodes): comp[i] = min(j for j in range(nodes) if reach[i][j] and reach[j][i])
    comps = sorted(set(comp.values()))
    def column(cm): return tuple(((comp[2 * j] == cm) ^ (comp[2 * j + 1] == cm)) if j in differing else 0 for j in range(J))
    infl = [cm for cm in comps if any(column(cm))]; assert len(infl) <= 2 * J
    less = lambda p, q: p != q and reach[p][q]
    # width of the induced order on influential components (brute force)
    width = 0; best = ()
    for sz in range(len(infl), 0, -1):
        for sub in itertools.combinations(infl, sz):
            if all(not less(p, q) and not less(q, p) for p, q in itertools.combinations(sub, 2)): width = sz; best = sub; break
        if width: break
    assert len(cs) <= (2 * J + 1) ** max(width, 0) if infl else len(cs) == 1
    if width:
        succ = {cm for cm in comps if any(less(p, cm) for p in best)}; assert not (succ & set(best))
        for bits in itertools.product((0, 1), repeat=width):
            val = {cm: 1 for cm in succ}; val.update({cm: b for cm, b in zip(best, bits)})
            x = sum(val.get(comp[i], 0) << i for i in range(nodes)); assert all(not ((x >> u) & 1) or ((x >> v) & 1) for u, v in edges)
        rows = [[int((comp[2 * j] == cm) ^ (comp[2 * j + 1] == cm)) if j in differing else 0 for cm in best] for j in range(J)]
        assert all(sum(r) <= 2 for r in rows) and all(any(r[c] for r in rows) for c in range(width))
        rk = rank2([sum(b << i for i, b in enumerate(r)) for r in rows]); assert 2 * rk >= width; maxratio = max(maxratio, width / max(rk, 1))
    cases += 1
print(f"  {cases} random implication systems (3-6 pairs, 3-7 segments): distinct c <= (2J+1)^width; the antichain assignments are all legal; A has nonzero columns, row weight <= 2, rank >= columns/2 (largest columns/rank seen: {maxratio:.2f})")

print("V3")
for lgM in (4, 8, 12, 20, 40):
    M = 2.0 ** lgM; J = 64 * M * M; u = M + ceil(sqrt(4 * J * log2(2 * J + 1))); m = M + 2 * u
    e1 = 2 * J * log2(2 * J + 1) + 2 * m * u - 8 * u * u
    print(f"  M = 2^{lgM}, J = 64 M^2: u/M = {u / M:.1f}, m/u = {m / u:.3f} <= 3; log2(union bound) = 2J log2(2J+1) + 2mu - 8u^2 = {e1 / (J * log2(2 * J + 1)):.2f} * J log2(2J+1) < 0; 16u <= 2J: {16 * u <= 2 * J}; log2 of the count threshold 16u log2(2J+1) = {16 * u * log2(2 * J + 1) / (M * lgM ** 1.5):.1f} * M log^1.5 M")
u = 2; M = 1; m = M + 2 * u; fails = 0; trials = 20000; rho = 8 * u
for _ in range(trials):
    Hm = np.random.randint(0, 2, size=(2 * m, rho)); rows = [int(sum(int(b) << i for i, b in enumerate(r))) for r in Hm]
    fails += rank2(rows) <= 2 * m - u
print(f"  toy Monte Carlo (u = 2, m = 5, a random 10 x 16 binary matrix standing for H on the image of A): codimension >= u in {fails} of {trials} trials; bound 2^(2mu - 8u^2) = 2^{2 * m * u - 8 * u * u}")
