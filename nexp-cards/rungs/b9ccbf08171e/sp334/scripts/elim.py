#!/usr/bin/env python3
"""Rank-versus-count elimination of pair labels (child card ac881ebde24f), on top of patterns.py.

For a pair (i,j) with F = F2(u_i/u_j) of degree X and B = T(u_i,u_j,-,-) != 0:
  rank_F2(B) = X * rank_F(beta) >= 2X                                    (trace lift, beta alternating)
  rank_F2(B) <= term rank of the Gram matrix G[k,l] = B(u_k,u_l).
G[k,l] != 0 needs (i,j,k,l) to be an admissible pattern; row k then has a type
(f_ik, f_jk) = (E, E'), and u_k lies in E u_i  n  E' u_j, an F2-space of dimension gcd(E,E')
that contains u_i iff X | E' and u_j iff X | E.  Capacity of a type (E,E') =
gcd(E,E') - [X|E'] - [X|E].  Term rank <= max flow: source -> row type (capacity) ->
column type (if some admissible pattern has k of the row type and l of the column type) -> sink.
If the flow bound is < 2X for every placement of label X, no pair with label X lies in a nonzero
4-set; X is removed from the allowed labels and the patterns are recomputed.  Repeat to a fixpoint.
Patterns (default): all six labels pairwise incomparable (L1 opposite pairs, L5 adjacent pairs:
rad B_ij is an F_ij-subspace containing u_i), triangle lcm rule, index >= 3; --noadj drops L5.
The flow bound uses per-type capacities only (types with nested subspaces are not merged), so it
is a valid but possibly weak upper bound.  Second bound: all u_k of row types lie in
u_i * span(first components) (dimension from subfield_span.py), minus u_i (and u_j if X divides a
first component); same with second components and u_j.  The smaller bound is used.
Usage: python3 -I elim.py N [N ...] [--noadj]
"""
import sys
from math import gcd
from itertools import permutations

sys.setrecursionlimit(10000)
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from patterns import PAIRS, IDX, TRI, OPP, lcm, e  # noqa: E402
from subfield_span import dim_span  # noqa: E402


ADJ = '--noadj' not in sys.argv


def patterns_with(n, labels, adj=None):
    """admissible label patterns; adj (default on unless --noadj): all six labels pairwise
    incomparable (L1 for opposite pairs, radical lemma L5 for adjacent pairs)"""
    if adj is None:
        adj = ADJ
    lab = list(labels)
    checks = [[] for _ in range(6)]
    incomp = list(OPP)
    if adj:
        incomp = [(p, q) for a, p in enumerate(PAIRS) for q in PAIRS[a + 1:]]
    for (i, j), (k, l) in incomp:
        x, y = e(i, j), e(k, l)
        checks[max(x, y)].append(('opp', x, y))
    for a, b, c in TRI:
        for (p, q, r) in ((a, b, c), (a, c, b), (b, c, a)):
            t = (e(p, q), e(p, r), e(r, q))
            checks[max(t)].append(('tri',) + t)
    out = []
    f = [0] * 6

    def ok(pos):
        for ch in checks[pos]:
            if ch[0] == 'opp':
                x, y = f[ch[1]], f[ch[2]]
                if x % y == 0 or y % x == 0:
                    return False
            elif lcm(f[ch[2]], f[ch[3]]) % f[ch[1]] != 0:
                return False
        return True

    def rec(pos):
        if pos == 6:
            out.append(tuple(f))
            return
        for d in lab:
            f[pos] = d
            if ok(pos):
                rec(pos + 1)

    rec(0)
    return out


def maxflow(nodes_src, nodes_snk, cap_src, cap_snk, edges):
    # simple augmenting-path max flow on a bipartite graph with infinite middle edges
    S, T = 'S', 'T'
    g = {}

    def add(u, v, c):
        g.setdefault(u, {})
        g.setdefault(v, {})
        g[u][v] = g[u].get(v, 0) + c
        g[v].setdefault(u, 0)

    for t in nodes_src:
        add(S, ('r', t), cap_src[t])
    for t in nodes_snk:
        add(('c', t), T, cap_snk[t])
    for a, b in edges:
        add(('r', a), ('c', b), 10 ** 9)
    flow = 0
    while True:
        prev = {S: None}
        stack = [S]
        while stack and T not in prev:
            u = stack.pop()
            for v, c in g.get(u, {}).items():
                if c > 0 and v not in prev:
                    prev[v] = u
                    stack.append(v)
        if T not in prev:
            return flow
        path = []
        v = T
        while prev[v] is not None:
            path.append((prev[v], v))
            v = prev[v]
        aug = min(g[u][v] for u, v in path)
        for u, v in path:
            g[u][v] -= aug
            g[v][u] += aug
        flow += aug


def bound_for_label(X, pats):
    """Max over nothing: the bound depends only on X and the pattern set; returns
    (flow bound, types, compat) for a pair (i,j) with label X."""
    types = set()
    compat = set()
    for f in pats:
        for (i, j) in permutations(range(4), 2):
            if f[e(i, j)] != X:
                continue
            k, l = [v for v in range(4) if v not in (i, j)]
            tk = (f[e(i, k)], f[e(j, k)])
            tl = (f[e(i, l)], f[e(j, l)])
            types.add(tk)
            types.add(tl)
            compat.add((tk, tl))
            compat.add((tl, tk))
    if not types:
        return None, types, compat
    cap = {}
    for (E, E2) in types:
        c = gcd(E, E2) - (1 if E2 % X == 0 else 0) - (1 if E % X == 0 else 0)
        cap[(E, E2)] = max(c, 0)
    fl = maxflow(types, types, cap, cap, compat)
    # all row vectors u_k (and u_i) lie in u_i * (F2-span of the first components), likewise
    # u_k and u_j in u_j * (span of the second components); the u_k are F2-independent
    E1 = set(t[0] for t in types)
    E2 = set(t[1] for t in types)
    b1 = dim_span(E1) - 1 - (1 if any(x % X == 0 for x in E1) else 0)
    b2 = dim_span(E2) - 1 - (1 if any(x % X == 0 for x in E2) else 0)
    return min(fl, b1, b2), types, compat, cap


def run(n, verbose=True):
    labels = [d for d in range(2, n) if n % d == 0 and n // d >= 3]
    rnd = 0
    while True:
        pats = patterns_with(n, labels)
        rnd += 1
        if verbose:
            print(f"n={n} round {rnd}: labels {labels}, {len(pats)} patterns")
        if not pats:
            print(f"n={n}: ALL ELIMINATED (no admissible 4-set pattern remains)")
            return []
        removed = []
        for X in sorted(set(x for f in pats for x in f), reverse=True):
            res = bound_for_label(X, pats)
            fl = res[0]
            if verbose:
                cap = res[3]
                print(f"   label {X}: flow bound {fl} vs needed {2 * X};"
                      f" types/cap {sorted(cap.items())}")
            if fl < 2 * X:
                removed.append(X)
        used = set(x for f in pats for x in f)
        newlabels = [d for d in labels if d in used and d not in removed]
        if newlabels == labels:
            print(f"n={n}: FIXPOINT, surviving labels {labels}, {len(pats)} patterns")
            return pats
        labels = newlabels


if __name__ == '__main__':
    for a in sys.argv[1:]:
        if a.startswith('--'):
            continue
        run(int(a))
        print()
