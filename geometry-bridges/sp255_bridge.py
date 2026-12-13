#!/usr/bin/env python3
"""Project 255: toy checks of threshold-circuit -> geometry reductions (self-contained).

Inputs: n bits split into halves x, y.  Bottom gates are MAJ-type: G_j(x,y) = [X_j(x) + Y_j(y) >= T_j], where X_j, Y_j count
ones among chosen literals of each half.  Vectors (as in Chen 2018, Lemma 4.3, as reported to me):
  u_j(x) = one-hot of X_j(x) in {0,1}^(s+1);   v_j(y)_i = [i + Y_j(y) >= T_j];   G_j(x,y) = <u_j(x), v_j(y)>.
 T0  THR o MAJ:  top value L(x,y) = sum_j W_j G_j(x,y) equals the weighted inner product sum_j W_j <u_j(x), v_j(y)> for
     every pair, so SAT = [max over pairs >= T]: checked against brute force.
 T1  Constant top fan-in k over THR o MAJ circuits sharing the bottom layer, arbitrary top function f on k bits:
     SAT = exists pair and accepting pattern a with (IP_t >= T_t iff a_t = 1 for all t): checked against brute force.
     Also the collapse AND_k of disjoint ORs = [sum of all terms = k], and the term count (s+1)^k of the expansion
     into exact-threshold circuits.
 T2  Top AND of K middle gates (K large): SAT = some point v(y) lies in the wedge of K halfspaces given by x
     (normals a_t(x) = (W_tj u_j(x))_j, offsets T_t): checked against brute force.
     Top OR of K: K separate Max-IP instances.  Top THR with weights V_t: maximum weighted halfspace depth."""
import itertools, random
import numpy as np
random.seed(255); np.random.seed(255)
def make_bottom(n, s, fan):
    h = n // 2; gates = []
    for _ in range(s):
        lits = [(i, random.randint(0, 1)) for i in random.sample(range(n), fan)]   # (variable, negated?)
        gates.append((lits, random.randint(1, fan)))
    return gates
def half_counts(gates, n):
    h = n // 2; X = np.zeros((1 << h, len(gates)), dtype=np.int64); Y = np.zeros((1 << (n - h), len(gates)), dtype=np.int64)
    for j, (lits, T) in enumerate(gates):
        for (i, neg) in lits:
            if i < h: X[:, j] += ((np.arange(1 << h) >> i) & 1) ^ neg
            else: Y[:, j] += ((np.arange(1 << (n - h)) >> (i - h)) & 1) ^ neg
    return X, Y
def vectors(gates, X, Y, fan):
    s = len(gates); d = fan + 1; U = np.zeros((X.shape[0], s, d), dtype=np.int64); V = np.zeros((Y.shape[0], s, d), dtype=np.int64)
    for j, (lits, T) in enumerate(gates):
        U[np.arange(X.shape[0]), j, X[:, j]] = 1
        for i in range(d): V[:, j, i] = (i + Y[:, j] >= T)
    return U, V
def brute_bottom(gates, X, Y):
    T = np.array([g[1] for g in gates]); return (X[:, None, :] + Y[None, :, :] >= T[None, None, :]).astype(np.int64)   # [x, y, j]
n, s, fan = 12, 9, 6; okT0 = True; okT1 = True; okT2 = True
for trial in range(25):
    gates = make_bottom(n, s, fan); X, Y = half_counts(gates, n); U, V = vectors(gates, X, Y, fan); G = brute_bottom(gates, X, Y)
    assert (np.einsum('xjd,yjd->xyj', U, V) == G).all()                      # G_j = <u_j, v_j>
    # T0
    W = np.random.randint(-5, 6, size=s); T = random.randint(-3, 6); L = G @ W
    wip = np.einsum('xjd,j,yjd->xy', U, W, V); okT0 &= bool((wip == L).all()) and (wip.max() >= T) == bool((L >= T).any())
    # T1: k = 3 middle gates, arbitrary top function
    k = 3; Wk = np.random.randint(-5, 6, size=(k, s)); Tk = np.random.randint(-2, 5, size=k); f = [random.randint(0, 1) for _ in range(1 << k)]
    mid = (np.einsum('xyj,tj->xyt', G, Wk) >= Tk[None, None, :]).astype(np.int64); idx = (mid * (1 << np.arange(k))[None, None, :]).sum(axis=2)
    sat_brute = bool(np.array(f)[idx].any()); ips = np.einsum('xjd,tj,yjd->xyt', U, Wk, V); sat_geo = False
    for a in range(1 << k):
        if f[a]:
            cond = np.ones(ips.shape[:2], dtype=bool)
            for t in range(k): cond &= ((ips[:, :, t] >= Tk[t]) == bool((a >> t) & 1))
            sat_geo |= bool(cond.any())
    okT1 &= sat_geo == sat_brute
    # T2: K middle gates under AND, OR, weighted THR
    K = 8; WK = np.random.randint(-5, 6, size=(K, s)); TK = np.random.randint(-6, 1, size=K); VK = np.random.randint(-3, 4, size=K); Ttop = random.randint(0, 4)
    midK = (np.einsum('xyj,tj->xyt', G, WK) >= TK[None, None, :])
    A = np.einsum('tj,xjd->xtjd', WK, U).reshape(U.shape[0], K, -1); Pts = V.reshape(V.shape[0], -1)      # normals of the K halfspaces of x; points v(y)
    inside = np.einsum('xtD,yD->xyt', A, Pts) >= TK[None, None, :]
    okT2 &= bool((inside == midK).all()) and bool(inside.all(axis=2).any()) == bool(midK.all(axis=2).any()) and bool(inside.any(axis=2).any()) == bool(midK.any(axis=2).any())
    depth = (inside * VK[None, None, :]).sum(axis=2); okT2 &= (depth.max() >= Ttop) == bool(((midK * VK[None, None, :]).sum(axis=2) >= Ttop).any())
print(f"T0: THR o MAJ on {n} inputs, {s} bottom gates of fan-in {fan}: weighted inner product = top linear form on all {1 << n} pairs, SAT = Max-IP threshold, in 25 random circuits: {okT0}; dimension s (fan+1) = {s * (fan + 1)}, vectors per side {1 << (n // 2)}")
print(f"T1: constant top fan-in 3, arbitrary top function: SAT = exists pair and accepting pattern of the 3 inner-product thresholds: {okT1}")
ok_coll = True
for _ in range(2000):
    k = random.randint(1, 5); groups = [[0] * random.randint(1, 4) for _ in range(k)]
    for g in groups:
        if random.random() < 0.7: g[random.randrange(len(g))] = 1          # disjoint OR: at most one term true
    ok_coll &= all(any(g) for g in groups) == (sum(sum(g) for g in groups) == k)
print(f"    AND of k disjoint ORs = [sum of all terms = k]: {ok_coll}; but expanding AND_k of DOR_(s') into separate exact circuits needs s'^k terms: k = 3, s' = 100: {100 ** 3}; k = log2(n) = 10: {100 ** 10:.1e}")
print(f"T2: 8 middle gates: wedge membership (K halfspaces with normals (W_tj u_j(x))_j) equals the middle layer on all pairs; AND top = wedge emptiness, OR top = K Max-IP instances, THR top = maximum weighted depth: {okT2}; point dimension {s * (fan + 1)}")
assert okT0 and okT1 and okT2 and ok_coll
