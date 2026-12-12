#!/usr/bin/env python3
"""Exact brute-force checks of the correction-chain certificate (project 125).

Model: a depth-d binary query tree, one query per round.  A node is the tuple of answers so
far.  query(node) names a query; V[q] is the set of witnesses satisfying q.  A reported run is
a leaf (answers b_1..b_d) with, for every YES answer, a witness satisfying that node's query;
NO answers need nothing.  out(run) is a function of the answers.
A chain x_0..x_m must satisfy (the post's rules, Lean `pooled`):
  clean(x_i, x_j) for all i <= j: no YES witness of x_i satisfies a NO query of x_j;
  consecutive outputs differ, and some YES witness of x_(i+1) satisfies a NO query of x_i.
m* = the largest m.  Computed by exhaustive depth-first search.

Cases:
 1. distinct singletons: every node its own query with its own single witness; out = last answer.
    Claim: m* = 2^d - 1.
 2. one common singleton query at every node: claim m* <= 1.
 3. prefix search: the query at a node with answers p is "some solution has prefix p+1" for a
    solution set Sol of d-bit strings; witnesses are solutions.  Checked: m* <= |Sol|, and
    m* <= (number of distinct satisfiable queries in the tree) in every case.
Also in every case: the tag rule at m = m* accepts exactly the true output."""
import itertools, random

def analyse(d, query, V, out):
    nodes = [p for k in range(d) for p in itertools.product((0, 1), repeat=k)]
    runs = []
    for leaf in itertools.product((0, 1), repeat=d):
        yes_nodes = [leaf[:k] for k in range(d) if leaf[k] == 1]
        no_q = frozenset(query(leaf[:k]) for k in range(d) if leaf[k] == 0)
        opts = [sorted(V[query(v)]) for v in yes_nodes]
        if any(not o for o in opts): continue
        for ws in itertools.product(*opts):
            runs.append((leaf, frozenset(ws), no_q))
    def sat(w, qs): return any(w in V[q] for q in qs)
    def clean(x, y): return not any(sat(w, y[2]) for w in x[1])
    runs = [x for x in runs if clean(x, x)]
    best = [0, None]
    def dfs(chain):
        if len(chain) - 1 > best[0]: best[0] = len(chain) - 1; best[1] = list(chain)
        last = chain[-1]
        for y in runs:
            if out(y[0]) == out(last[0]): continue
            if not any(sat(w, last[2]) for w in y[1]): continue
            if all(clean(x, y) for x in chain) and clean(y, y):
                chain.append(y); dfs(chain); chain.pop()
    for x in runs: dfs([x])
    # the true run: answer YES exactly when the query is satisfiable
    leaf = ()
    for k in range(d): leaf = leaf + (1 if V[query(leaf)] else 0,)
    ends = {out(c[0]) for c in [best[1][-1]]} if best[1] else set()
    # all maximal chains end at the true output
    ok = True
    def dfs2(chain):
        nonlocal ok
        if len(chain) - 1 == best[0] and out(chain[-1][0]) != out(leaf): ok = False
        last = chain[-1]
        for y in runs:
            if out(y[0]) == out(last[0]): continue
            if not any(sat(w, last[2]) for w in y[1]): continue
            if all(clean(x, y) for x in chain):
                chain.append(y); dfs2(chain); chain.pop()
    for x in runs: dfs2([x])
    satq = len({query(v) for v in nodes if V[query(v)]})
    return best[0], ok, satq

last = lambda leaf: leaf[-1]
for d in (1, 2, 3):
    V = {p: {p} for k in range(d) for p in itertools.product((0, 1), repeat=k)}
    m, ok, satq = analyse(d, lambda v: v, V, last)
    print(f"1. distinct singletons, depth {d}: m* = {m} (claim 2^d - 1 = {2 ** d - 1}); "
          f"every longest chain ends at the true output: {ok}")
    assert m == 2 ** d - 1 and ok
for d in (1, 2, 3):
    m, ok, satq = analyse(d, lambda v: "q", {"q": {"w"}}, last)
    print(f"2. one common singleton, depth {d}: m* = {m} (claim <= 1); ends at the true output: {ok}")
    assert m <= 1 and ok
random.seed(3); cases = 0; worst = (0, 0)
for d in (2, 3):
    for trial in range(60 if d == 2 else 40):
        Sol = {s for s in itertools.product((0, 1), repeat=d) if random.random() < 0.45}
        V = {p: {s for s in Sol if s[:len(p) + 1] == p + (1,)}
             for k in range(d) for p in itertools.product((0, 1), repeat=k)}
        for outf in (last, lambda leaf: sum(leaf) & 1):
            m, ok, satq = analyse(d, lambda v: v, V, outf)
            assert m <= len(Sol) and m <= satq and ok
            if m > worst[0]: worst = (m, len(Sol))
            cases += 1
print(f"3. prefix search: {cases} random solution sets (depth 2, 3; two output rules): "
      f"m* <= number of solutions and <= number of satisfiable queries; longest chains end at the "
      f"true output; largest m* seen {worst[0]} with {worst[1]} solutions")
