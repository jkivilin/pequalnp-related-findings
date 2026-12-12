#!/usr/bin/env python3
"""Exact simulation of the lazy adversary of post 20338330 on small instances (rational
arithmetic for the potential).

M rows, U columns.  A deterministic adaptive preprocessor asks Q existential queries; a query
is a finite list of paths, a path a set of at most T (cell, bit) probes; the record is the
first b answers.  Lists L(z, i) of K columns are fixed in advance for every record z and row.
Adversary: answer yes iff some path is consistent with the commitments and (committed
positives + its new positives) is legal, i.e. every subset A has W(A) <= 2^b (1 + |A|/H),
with W(A) = sum_z lam^(number of rows i whose list L(z, i) meets A); freeze that path.
At the end: a row i missed by its list under the actual record; exclude in row i the
committed zeros, the list, and the columns of load > 2^b/(H lam); all other columns of row i
positive; other rows keep only committed positives.

Checked in every run:
  - a missed row exists; row i has at most B zeros; every other row has at most H ones;
  - every yes answer has an accepting path in the final oracle;
  - every no answer has NO accepting path in the final oracle (all its paths enumerated);
  - the actual list of row i contains no positive;
  - the final positive set satisfies the legality inequality on every set A + F with A a
    subset of the committed positives and F up to T fresh cells (sampled F).
Also a variant with cross-row probes of bounded record dependence (DONE.md section 3): a
forbidden cell set C that paths may not make positive and that row i excludes."""
import itertools, random
from fractions import Fraction as Fr

def run(seed, M, U, Q, T, b, K, lam, B, cross=False):
    rnd = random.Random(seed)
    H = max(1, Q * T)
    assert M * (lam.bit_length() - 1) > b + 1 and H + K + 2 * H * lam * K <= B < U // 2
    records = list(itertools.product((0, 1), repeat=b))
    hot = rnd.sample(range(U), 6)                           # a few popular columns, to create collisions
    def randcol(): return rnd.choice(hot) if rnd.random() < 0.6 else rnd.randrange(U)
    L = {(z, i): {randcol() for _ in range(K)} for z in records for i in range(M)}
    C = set()
    if cross:                                               # cells that solvers cross-probe (record-independent here)
        C = {(rnd.randrange(M), randcol()) for _ in range(8)}
    def W(A):
        tot = Fr(0)
        for z in records:
            h = sum(1 for i in range(M) if any((i, x) in A for x in L[(z, i)]))
            tot += Fr(lam) ** h
        return tot
    def legal(S):
        S = list(S)
        for k in range(len(S) + 1):
            for A in itertools.combinations(S, k):
                if W(set(A)) > Fr(2 ** b) * (1 + Fr(len(A), H)): return False
        return True
    def gen_query(history):
        r2 = random.Random(hash((seed, tuple(history))))
        paths = []
        for _ in range(r2.randint(1, 5)):
            p = {}
            for _ in range(r2.randint(1, T)):
                cell = (r2.randrange(M), r2.choice(hot) if r2.random() < 0.6 else r2.randrange(U))
                p[cell] = 1 if r2.random() < 0.7 else 0
            paths.append(p)
        return paths
    S, Nz = set(), set(); history = []; asked = []
    for q in range(Q):
        paths = gen_query(history); ans = 0; chosen = None
        for p in paths:
            pos = {c for c, v in p.items() if v == 1}; zer = {c for c, v in p.items() if v == 0}
            if pos & Nz or zer & S: continue
            if cross and (pos - S) & C: continue
            if legal(S | pos): ans = 1; chosen = p; S |= pos; Nz |= zer; break
        history.append(ans); asked.append((paths, ans, chosen))
    assert legal(S) and len(S) <= H
    z = tuple(history[:b]) + (0,) * max(0, b - len(history))
    missed = [i for i in range(M) if not any((i, x) in S for x in L[(z, i)])]
    assert missed, "no missed row"
    i = missed[0]
    load = {}
    for zz in records:
        h = sum(1 for j in range(M) if any((j, x) in S for x in L[(zz, j)]))
        for x in L[(zz, i)]: load[x] = load.get(x, 0) + Fr(lam) ** h
    thr = Fr(2 ** b, H * lam)
    excl = {x for (r, x) in Nz if r == i} | set(L[(z, i)]) | {x for x, v in load.items() if v > thr}
    if cross: excl |= {x for (r, x) in C if r == i}
    excl -= {x for (r, x) in S if r == i}
    P = set(S) | {(i, x) for x in range(U) if x not in excl}
    zeros_i = U - sum(1 for (r, x) in P if r == i)
    assert zeros_i <= B + (len([c for c in C if c[0] == i]) if cross else 0)
    for r in range(M):
        if r != i: assert sum(1 for (rr, x) in P if rr == r) <= H
    assert not any((i, x) in P for x in L[(z, i)])
    def accepts(p): return all(((c in P) == (v == 1)) for c, v in p.items())
    for paths, ans, chosen in asked:
        if ans: assert accepts(chosen), "a yes answer lost its path"
        else: assert not any(accepts(p) for p in paths), "a no answer became true"
    fresh = [(i, x) for x in range(U) if (i, x) in P and (i, x) not in S]
    Sl = list(S)
    for _ in range(40):
        A = set(rnd.sample(Sl, rnd.randint(0, len(Sl))))
        F = set(rnd.sample(fresh, rnd.randint(1, T)))
        assert W(A | F) <= Fr(2 ** b) * (1 + Fr(len(A | F), H))
    return sum(1 for a in history if a), len(S), zeros_i

for name, kw, trials in (("M = 5, U = 256, Q = 3, T = 2, b = 2, K = 2, lambda = 2, B = 120", dict(M=5, U=256, Q=3, T=2, b=2, K=2, lam=2, B=120), 400),
                         ("M = 3, U = 512, Q = 3, T = 2, b = 2, K = 2, lambda = 4, B = 250", dict(M=3, U=512, Q=3, T=2, b=2, K=2, lam=4, B=250), 300),
                         ("M = 6, U = 512, Q = 4, T = 2, b = 3, K = 1, lambda = 2, B = 250", dict(M=6, U=512, Q=4, T=2, b=3, K=1, lam=2, B=250), 200)):
    yes = 0; smax = 0; zmax = 0
    for s in range(trials):
        y, ls, zi = run(s, **kw); yes += y; smax = max(smax, ls); zmax = max(zmax, zi)
    print(f"{name}: {trials} adaptive runs, all checks pass; yes answers {yes} of {trials * kw['Q']}; "
          f"largest committed set {smax}; most zeros in the dense row {zmax}")
kw = dict(M=5, U=256, Q=3, T=2, b=2, K=2, lam=2, B=120)
for s in range(300): run(1000 + s, cross=True, **kw)
print("cross-row variant with a forbidden cell set (record-independent cross probes): 300 runs, all checks pass")
