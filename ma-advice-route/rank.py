#!/usr/bin/env python3
"""Project 161: exact toy checks for post 20341193 (linear algebra over F_2 with bitmasks).

Toy: a random 0/1 matrix (rows = query strings, some rows zero = unsatisfiable), a family
of "circuits", each with a deterministic solver run of s = 3 batches; the queries of a
batch depend on the circuit and on the answers to its earlier batches.

K1  A nonsingular minor of size equal to the rank of a set of rows: every nonzero vector
    of the row span is nonzero on one of the minor's columns (random instances).
K2  For every t and every tuple that maximises the cumulative rank vector lexicographically
    (V_t): choose minor columns per batch; simulate any further circuit D with the pooled
    columns (answer yes iff the row is nonzero on a pooled column).  Whenever that
    simulation differs from D's true run, the tuple with D appended has a
    lexicographically greater vector.
K3  Whenever V_t > V_(t-1), deleting any member of a maximising t-tuple lowers some
    coordinate; members sharing a batch have private pivot rows that are independent
    modulo the rows of the other members.
K4  At the tag V_t, a tuple whose simulated run certifies the coordinates as lower bounds
    is a maximising tuple and its simulated run is its true run (checked by running the
    certification for every tuple)."""
import itertools, random
random.seed(161)

def rank_rows(rows):
    basis = []
    for r in rows:
        for b in basis: r = min(r, r ^ b)
        if r: basis.append(r)
    return len(basis), basis
def in_span(basis, r):
    for b in basis: r = min(r, r ^ b)
    return r == 0
def pivot_columns(rows, ncols):
    """columns of a nonsingular minor of size rank(rows)"""
    cols = []; work = list(rows)
    for c in range(ncols):
        piv = next((i for i, r in enumerate(work) if (r >> c) & 1), None)
        if piv is None: continue
        p = work.pop(piv); cols.append(c)
        work = [r ^ p if (r >> c) & 1 else r for r in work]
    return cols

print("K1")
cnt = 0
for _ in range(3000):
    nc = random.randint(3, 10); rows = [random.getrandbits(nc) if random.random() < 0.7 else 0 for _ in range(random.randint(1, 8))]
    rk, basis = rank_rows(rows); cols = pivot_columns(rows, nc); assert len(cols) == rk
    mask = sum(1 << c for c in cols)
    for m in range(1, 1 << len(basis)):
        v = 0
        for i in range(len(basis)):
            if (m >> i) & 1: v ^= basis[i]
        assert v & mask; cnt += 1
print(f"  3000 random row sets, {cnt} nonzero span vectors: each is nonzero on a column of the minor")

S = 3
def make_instance(seed):
    rng = random.Random(seed); nq, nc, ncirc = 22, 9, 6
    M = [rng.getrandbits(nc) if rng.random() < 0.6 else 0 for _ in range(nq)]
    table = {}
    def queries(circ, batch, hist):
        key = (circ, batch, hist)
        if key not in table: table[key] = tuple(rng.sample(range(nq), 2))
        return table[key]
    return M, nc, ncirc, queries
def run(M, queries, circ, answer):
    """returns the list of query sets per batch and the answer history, with `answer(q)` deciding each query"""
    hist = (); out = []
    for b in range(S):
        qs = queries(circ, b, hist); out.append(qs); hist = hist + tuple(answer(q) for q in qs)
    return out, hist
def true_vec(M, queries, tup):
    runs = [run(M, queries, c, lambda q: M[q] != 0)[0] for c in tup]; vec = []
    for b in range(S):
        rows = [M[q] for r in runs for bb in range(b + 1) for q in r[bb]]; vec.append(rank_rows(rows)[0])
    return tuple(vec), runs

k2 = k3 = k4 = 0
for seed in range(60):
    M, nc, ncirc, queries = make_instance(seed); V = {0: (0,) * S}
    for t in (1, 2, 3):
        tuples = list(itertools.combinations_with_replacement(range(ncirc), t))
        vecs = {tp: true_vec(M, queries, tp) for tp in tuples}
        Vt = max(v[0] for v in vecs.values()); V[t] = Vt
        maxi = [tp for tp in tuples if vecs[tp][0] == Vt]
        # K4: certification at the tag V_t for every tuple
        for tp in tuples:
            cols_so_far = 0; hists = [() for _ in tp]; allq = [[] for _ in tp]; ok = True; exact = True
            for b in range(S):
                newq = [queries(c, b, hists[i]) for i, c in enumerate(tp)]
                for i in range(len(tp)): allq[i] += list(newq[i])
                rows = [M[q] for qq in allq for q in qq]
                if rank_rows(rows)[0] < Vt[b]: ok = False; break          # no minor of the required size exists
                cols = pivot_columns(rows, nc); mask = sum(1 << c for c in cols)
                for i in range(len(tp)):
                    ans = tuple(bool(M[q] & mask) for q in newq[i]); exact &= ans == tuple(M[q] != 0 for q in newq[i]); hists[i] += ans
            if ok:
                assert tp in maxi and exact; k4 += 1
        # K2
        for tp in maxi:
            runs = vecs[tp][1]; pooled = 0
            for b in range(S):
                rows = [M[q] for r in runs for bb in range(b + 1) for q in r[bb]]
                for c in pivot_columns(rows, nc): pooled |= 1 << c
            for D in range(ncirc):
                sim = run(M, queries, D, lambda q: bool(M[q] & pooled)); tru = run(M, queries, D, lambda q: M[q] != 0)
                if sim != tru:
                    v2 = true_vec(M, queries, tuple(sorted(tp + (D,))))[0]; assert v2 > Vt; k2 += 1
        # K3
        if t >= 2 and V[t] > V[t - 1]:
            for tp in maxi:
                runs = vecs[tp][1]; drop = {}
                for i in range(t):
                    rest = tp[:i] + tp[i + 1:]; v = true_vec(M, queries, rest)[0]
                    bs = [b for b in range(S) if v[b] < Vt[b]]; assert bs; drop[i] = bs[0]
                for b in set(drop.values()):
                    I = [i for i in drop if drop[i] == b]; piv = {}
                    for i in I:
                        others = [M[q] for j, r in enumerate(runs) if j != i for bb in range(b + 1) for q in r[bb]]
                        ob = rank_rows(others)[1]
                        piv[i] = next(M[q] for bb in range(b + 1) for q in runs[i][bb] if not in_span(ob, M[q]))
                    outside = rank_rows([M[q] for j, r in enumerate(runs) if j not in I for bb in range(b + 1) for q in r[bb]])[1]
                    assert rank_rows(outside + [piv[i] for i in I])[0] == len(outside) + len(I); k3 += 1
print(f"K2  60 toy instances: {k2} cases where the pooled simulation differs from the true run; in each the extended tuple has a lexicographically greater vector")
print(f"K3  {k3} groups of members sharing a batch: deletion lowers a coordinate, and the private pivots are independent modulo the other rows")
print(f"K4  {k4} certified (tuple, tag V_t) pairs: all are maximising tuples with exact simulated runs")
