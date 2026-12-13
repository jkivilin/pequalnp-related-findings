#!/usr/bin/env python3
"""Toy run of the fixing adversary at t = 1 (DONE.md, Theorem 3).

Black-box row model.  Rows w < 2^m, tapes y < 2^r, zero sets Z[w] (bitmasks);
a tape outside Z[w] is a solution of row w.  NO instance: every |Z[w]| <= 2^r/3.
Length-1 prefixes P = (w, y, z) with a pad z of one tape.
Probes at the empty history print the constants 0..7; probes after P print
y, z and six hashed "extractor" values of P.  Row w is missed after P iff every
probe output is a zero of w.  M = rows missed at the empty history.
A_1 = {(w, y, z): w in M, y a solution of w}; B_1 = live ones.

Robustly sound pair families (X <=> Y on every instance with a perfect row):
  G_t : Y = true,                        X = some row has all tapes of list G_t as zeros
  C_j : Y = some legal prefix in cell j, X = some live prefix in cell j
  K_j : Y = two legal prefixes in cell j, X = two live prefixes in cell j
Adversary: while some tag is active, take its Y-certificate, pick a fresh row w
(untouched by that certificate and by all frozen certificates), let the YES
instance "w perfect" supply the X-certificate, and add the points it queries
on w to Z[w].  Then freeze the rows that certificate touches.
The script checks the final instance from scratch: NO promise, M nonempty,
dead fraction, every tag inactive, and robust soundness on all 2^m YES
instances obtained by making one row perfect.
"""
import random
import numpy as np

M_BITS, R_BITS = 6, 6
NROW, NTAPE = 1 << M_BITS, 1 << R_BITS
ZMAX = NTAPE // 3                      # NO promise: at most a third zeros
CONST = (1 << 8) - 1                   # constants 0..7 printed at the empty history
NCELL, LISTLEN, NEXT = 16, 12, 8


def popcount(x):
    return bin(int(x)).count("1")


def splitmix(x):
    x = x.copy()
    x ^= x >> np.uint64(30)
    x *= np.uint64(0xBF58476D1CE4E5B9)
    x ^= x >> np.uint64(27)
    x *= np.uint64(0x94D049BB133111EB)
    x ^= x >> np.uint64(31)
    return x


def build_prefixes():
    P = np.arange(NROW * NTAPE * NTAPE, dtype=np.uint64)
    w = (P // (NTAPE * NTAPE)).astype(np.int64)
    y = ((P // NTAPE) % NTAPE).astype(np.int64)
    z = (P % NTAPE).astype(np.int64)
    one = np.uint64(1)
    outs = (one << y.astype(np.uint64)) | (one << z.astype(np.uint64))
    for s in range(NEXT):
        h = splitmix(P + np.uint64((s + 1) * 0x9E3779B97F4A7C15 % (1 << 64)))
        outs |= one << (h % np.uint64(NTAPE))
    cell = splitmix(P + np.uint64(0x632BE59BD9B4E019)) % np.uint64(NCELL)
    return w, y, outs, cell.astype(np.int64)


def state(Z, w, y, outs):
    Zarr = np.array(Z, dtype=np.uint64)
    inM = np.array([(CONST & ~Z[v]) == 0 for v in range(NROW)])
    ybit = (Zarr[w] >> y.astype(np.uint64)) & np.uint64(1)
    legal = inM[w] & (ybit == 0)
    live = np.zeros_like(legal)
    for v in range(NROW):
        live |= (outs & ~Zarr[v]) == 0
    live &= legal
    return inM, legal, live


def tags_status(Z, lists, legal, live, cell):
    """Return dict tag -> (Y, X)."""
    res = {}
    for t, L in enumerate(lists[:8]):
        res[("G", t)] = (True, any((L & ~Z[v]) == 0 for v in range(NROW)))
    cl = np.bincount(cell[legal], minlength=NCELL)
    cv = np.bincount(cell[live], minlength=NCELL)
    for j in range(NCELL):
        res[("C", j)] = (cl[j] >= 1, cv[j] >= 1)
        res[("K", j)] = (cl[j] >= 2, cv[j] >= 2)
    return res


def trial(seed, w, y, outs, cell, verbose=False):
    rng = random.Random(seed)
    lists = []
    for _ in range(NCELL):
        L = 0
        for v in rng.sample(range(NTAPE), LISTLEN):
            L |= 1 << v
        lists.append(L)
    # initial NO instance: 4 missed rows with dense zero sets containing 0..7,
    # all other rows with no zeros
    Z = []
    missed0 = rng.sample(range(NROW), 4)
    for v in range(NROW):
        if v in missed0:
            S = set(range(8)) | set(rng.sample(range(8, NTAPE), 8))
        else:
            S = set()
        Z.append(sum(1 << u for u in S))
    inM, legal, live = state(Z, w, y, outs)
    before = tags_status(Z, lists, legal, live, cell)
    active_before = sum(1 for k, (Y, X) in before.items() if Y and not X)
    live_before = int(live.sum())

    frozen, fixed, nfix = set(), set(), 0
    while True:
        st = tags_status(Z, lists, legal, live, cell)
        act = [k for k, (Y, X) in st.items() if Y and not X and k not in fixed]
        assert all(st[k][1] for k in fixed), "a fixed tag lost its X-certificate"
        if not act:
            break
        kind, j = act[0]
        if kind == "G":
            touched_c, pts = set(), lists[j]
        else:
            need = 1 if kind == "C" else 2
            cand = np.nonzero(legal & (cell == j))[0][:need]
            touched_c = {int(w[p]) for p in cand}
            pts = 0
            for p in cand:
                pts |= int(outs[p])
        fresh = [v for v in range(NROW)
                 if v not in frozen and v not in touched_c and v not in missed0]
        v = fresh[0]
        Z[v] |= pts                           # X-certificate of the YES instance "v perfect"
        assert popcount(Z[v]) <= ZMAX, "density broken"
        frozen |= touched_c | {v}
        fixed.add((kind, j))
        nfix += 1
        inM, legal, live = state(Z, w, y, outs)

    # final audit from scratch
    assert all(popcount(Z[v]) <= ZMAX for v in range(NROW))
    assert inM.any() and legal.any()
    st = tags_status(Z, lists, legal, live, cell)
    assert not any(Y and not X for Y, X in st.values())
    for u in range(NROW):                     # robust soundness on every "u perfect"
        Zy = list(Z)
        Zy[u] = (1 << NTAPE) - 1
        _, lg, lv = state(Zy, w, y, outs)
        for Y, X in tags_status(Zy, lists, lg, lv, cell).values():
            assert Y == X
    nleg, nlive = int(legal.sum()), int(live.sum())
    return dict(active_before=active_before, live_before=live_before, fixes=nfix, missed=int(inM.sum()),
                legal=nleg, live=nlive, dead=nleg - nlive,
                zmax=max(popcount(Z[v]) for v in range(NROW)))


def affine_contrast():
    """Rows whose zero sets are codim-2 affine subspaces of GF(2)^6 (density 1/4).
    The list {0, e_1..e_6} has a solution of every such row, so the single tag
    G = {0, e_i} is active on every NO instance built from these rows."""
    lam = [0] + [1 << i for i in range(R_BITS)]
    seen = set()
    for a in range(1, NTAPE):
        for b in range(1, NTAPE):
            if a == b:
                continue
            for ca in range(2):
                for cb in range(2):
                    S = frozenset(x for x in range(NTAPE)
                                  if popcount(x & a) % 2 == ca and popcount(x & b) % 2 == cb)
                    if len(S) == NTAPE // 4:
                        seen.add(S)
    bad = [S for S in seen if all(x in S for x in lam)]
    return len(seen), len(bad)


def main():
    w, y, outs, cell = build_prefixes()
    rows = [trial(seed, w, y, outs, cell) for seed in range(40)]
    tot = NROW * NTAPE * NTAPE
    print("toy: m=%d r=%d pad=%d bits, %d prefixes, %d tags (8 G, %d C, %d K)" % (M_BITS, R_BITS, R_BITS, tot, 8 + 2 * NCELL, NCELL, NCELL))
    print("trials: %d; every final instance passed the audit" % len(rows))
    for k in ("active_before", "live_before", "fixes", "missed", "legal", "live", "dead", "zmax"):
        v = [r[k] for r in rows]
        print("  %-14s min %6d  max %6d" % (k, min(v), max(v)))
    df = [r["dead"] / r["legal"] for r in rows]
    print("  dead fraction of A_1: min %.4f  max %.4f" % (min(df), max(df)))
    n, bad = affine_contrast()
    print("contrast: %d codim-2 affine zero sets; ones containing all of {0,e_i}: %d" % (n, bad))


if __name__ == "__main__":
    main()
