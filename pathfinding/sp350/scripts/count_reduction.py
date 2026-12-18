"""Exhaustive test of the substitution from Tseitin mod q (one-hot variables x_{e,a}, charge beta) to the
counting principle Count_q (NOTES.md, Section 3).

Universe: q elements (v, e, 1..q) for every incidence of a vertex v with an edge e, plus beta_v elements at v
(beta_v in {0,1}). For a flow f the outflow of v along e is o(v,e) = B_{v,e} f_e mod q.
Blocks of a flow:
  edge block of e = (u -> w) when o(u,e) != 0: the first o(u,e) elements of slot (u,e) and the first
      o(w,e) = q - o(u,e) elements of slot (w,e);
  vertex blocks of v: the remaining elements at v, in a fixed order, cut into consecutive groups of q
      (a last incomplete group is not a block).
Substitution: y_S := OR over the local value tuples under which S is a block (an edge variable for an edge
block; a function of the variables of the edges at v for a vertex block); y_S := 0 for every other q-set.
Checks:
 (T1) for every flow f: the blocks partition the universe iff B f = beta (so never, when sum beta != 0);
      and the number of uncovered elements is 0 exactly at the vertices whose equation holds.
 (T2) every clause of Count_q, after substitution, follows from the Tseitin clauses of the edges at ONE vertex
      and the vertex clauses of that vertex: checked on all 2^(q * deg) assignments of those variables,
      one-hot or not. The clauses are: (cover) OR_{S contains u} y_S for every element u; (disjoint)
      not y_S or not y_S' for intersecting S != S'.
"""
import itertools, sys

def run(name, nv, edges, beta, q):
    inc = {v: [(i, +1 if e[0] == v else -1) for i, e in enumerate(edges) if v in e] for v in range(nv)}
    def slot(v, e): return [("s", v, e, k) for k in range(1, q + 1)]
    def vertex_elems(v): return [("c", v, k) for k in range(beta[v])]
    universe = [x for v in range(nv) for (e, _) in inc[v] for x in slot(v, e)] + [x for v in range(nv) for x in vertex_elems(v)]
    def out(v, e, sgn, fe): return (sgn * fe) % q
    def edge_block(e, fe):
        u, w = edges[e]; a = fe % q
        if a == 0: return None
        return frozenset(slot(u, e)[:a] + slot(w, e)[:q - a])
    def vertex_blocks(v, vals):
        """vals: dict edge -> flow value on the edges at v. Returns (blocks, number of leftover elements)."""
        rest = []
        for (e, sgn) in inc[v]:
            rest += slot(v, e)[out(v, e, sgn, vals[e]):]
        rest += vertex_elems(v)
        full = len(rest) // q
        return [frozenset(rest[i * q:(i + 1) * q]) for i in range(full)], len(rest) - full * q
    # (T1)
    m = len(edges)
    for f in itertools.product(range(q), repeat=m):
        blocks = [b for e in range(m) for b in [edge_block(e, f[e])] if b]
        ok_all = True
        for v in range(nv):
            vb, left = vertex_blocks(v, {e: f[e] for (e, _) in inc[v]})
            blocks += vb
            holds = sum(sgn * f[e] for (e, sgn) in inc[v]) % q == beta[v] % q
            assert (left == 0) == holds, "leftover test"
            ok_all &= holds
        covered = [x for b in blocks for x in b]
        is_partition = len(covered) == len(set(covered)) and set(covered) == set(universe)
        assert len(covered) == len(set(covered)), "blocks overlap"
        assert is_partition == ok_all, "partition iff flow"
    # (T2) local consequence at each vertex
    nclauses = 0
    for v in range(nv):
        es = [e for (e, _) in inc[v]]; sg = dict(inc[v])
        # local sets: edge blocks of the edges at v, vertex blocks at v under every tuple
        local = {}
        for e in es:
            for a in range(1, q):
                local.setdefault(edge_block(e, a), []).append(("edge", e, a))
        for tup in itertools.product(range(q), repeat=len(es)):
            vb, _ = vertex_blocks(v, dict(zip(es, tup)))
            for b in vb:
                local.setdefault(b, []).append(("vert", tup))
        elems_v = [x for e in es for x in slot(v, e)] + vertex_elems(v)
        var = [(e, a) for e in es for a in range(q)]
        for bits in itertools.product((0, 1), repeat=len(var)):
            x = dict(zip(var, bits))
            # Tseitin clauses at v: one-hot on each edge at v, and no forbidden tuple
            if any(sum(x[(e, a)] for a in range(q)) != 1 for e in es): continue
            tup = tuple(next(a for a in range(q) if x[(e, a)]) for e in es)
            if sum(sg[e] * t for e, t in zip(es, tup)) % q != beta[v] % q: continue
            def y(S):
                return any((w[0] == "edge" and x[(w[1], w[2])]) or
                           (w[0] == "vert" and all(x[(e, t)] for e, t in zip(es, w[1]))) for w in local[S])
            on = [S for S in local if y(S)]
            for u in elems_v:
                assert any(u in S for S in on), "cover clause fails"
            for S, S2 in itertools.combinations(on, 2):
                assert not (S & S2), "disjointness clause fails"
        nclauses += len(elems_v) + sum(1 for S, S2 in itertools.combinations(local, 2) if S & S2)
        # elements of slots (w, e) at the other end of an edge are covered by the test at w
    widths = max(sum(1 for S in local if u in S) for u in elems_v)
    print(f"{name}: q={q}, vertices {nv}, edges {m}, universe {len(universe)} (mod q = {len(universe) % q}), "
          f"flows {q**m}; T1 and T2 ALL PASS; local clauses checked {nclauses}")

K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
PRISM = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
THETA = [(0, 1), (0, 1), (0, 1)]   # two vertices, three parallel edges
for q in (2, 3, 5):
    run("K4 unit charge", 4, K4, [1, 0, 0, 0], q)
for q in (2, 3):
    run("prism unit charge", 6, PRISM, [1, 0, 0, 0, 0, 0], q)
run("K4 charge (1,1,1,1), q=3", 4, K4, [1, 1, 1, 1], 3)
run("path with pendant (degrees 1,2,1)", 3, [(0, 1), (1, 2)], [0, 1, 0], 3)
run("path, charge on the degree-2 vertex", 3, [(0, 1), (1, 2)], [0, 1, 0], 2)
run("K4 charge (1,1,0,0), q=3 (two ones)", 4, K4, [1, 1, 0, 0], 3)
run("K4 charge (1,1,0,0), q=5 (two ones)", 4, K4, [1, 1, 0, 0], 5)
