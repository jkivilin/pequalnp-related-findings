"""Lex-leader symmetry breaking for the residual symmetries left after the
diagonal normalisation used in sc_sat.py / n2_sat.py (the witness permutation
of the matching {01,23} is the main diagonal, sorted as w01 cells, w23 cells,
constant cells).  Residual symmetries g (each maps normalised patterns to
normalised patterns): transpose; point relabelings (0 1) and (2 3) (they fix
the edges 01 and 23); simultaneous row+column swaps (i, i+1) inside a block
of equal diagonal labels.  For each g we add  pattern <=_lex g(pattern)
(row-major cells; label order E < K < edges in index order).  Sound: the
lex-least element of a pattern's orbit under the residual group satisfies
all these constraints.

add_lex(cls, pool, X, N, nlab, edge_offset, diag_blocks)
  diag_blocks: list of (start, end) index ranges of equal diagonal labels,
  or None to skip the block swaps (when the diagonal case is not fixed).
"""
import itertools

import checker as ck


def _edge_perm(pt):
    """Label permutation induced by a point permutation pt (dict)."""
    out = {}
    for k, (i, j) in enumerate(ck.EDGES):
        a, b = pt.get(i, i), pt.get(j, j)
        out[k] = ck.EIDX[(min(a, b), max(a, b))]
    return out


def add_lex(cls, pool, X, N, nlab, edge_offset, diag_blocks=None, tag="lex"):
    cells = [(r, c) for r in range(N) for c in range(N)]
    nconst = edge_offset  # labels below edge_offset are constants (fixed)

    def lab_map(ep):
        return {l: (l if l < nconst else edge_offset + ep[l - edge_offset]) for l in range(nlab)}

    gens = []
    ident = {k: k for k in range(10)}
    gens.append(("T", lambda r, c: (c, r), lab_map(ident)))
    gens.append(("p01", lambda r, c: (r, c), lab_map(_edge_perm({0: 1, 1: 0}))))
    gens.append(("p23", lambda r, c: (r, c), lab_map(_edge_perm({2: 3, 3: 2}))))
    if diag_blocks:
        for (s, e) in diag_blocks:
            for i in range(s, e - 1):
                sw = {i: i + 1, i + 1: i}
                gens.append(("sw%d" % i, (lambda sw: lambda r, c: (sw.get(r, r), sw.get(c, c)))(sw),
                             lab_map(ident)))
    # order-encoding of the pattern itself: geP[cell][v] <-> label >= v
    geP = {}
    for (r, c) in cells:
        for v in range(1, nlab):
            y = pool.id((tag, "geP", r, c, v))
            geP[r, c, v] = y
            labs = [X(r, c, l) for l in range(v, nlab)]
            cls.append([-y] + labs)
            for l in labs:
                cls.append([y, -l])
    for gname, cellmap, lmap in gens:
        inv = {v: k for k, v in lmap.items()}
        # image pattern Q: Q[cell] = lmap(P[src]) where g maps src -> cell.
        # all our cell maps are involutions, so src = cellmap(cell).
        geQ = {}
        for (r, c) in cells:
            sr, sc = cellmap(r, c)
            for v in range(1, nlab):
                y = pool.id((tag, gname, "geQ", r, c, v))
                geQ[r, c, v] = y
                labs = [X(sr, sc, inv[l]) for l in range(v, nlab)]
                cls.append([-y] + labs)
                for l in labs:
                    cls.append([y, -l])
        prev = None  # prefix-equal literal (None = true)
        for idx, (r, c) in enumerate(cells):
            # prev -> P[cell] <= Q[cell]
            for v in range(1, nlab):
                cl = [-geP[r, c, v], geQ[r, c, v]]
                cls.append(cl if prev is None else [-prev] + cl)
            if idx == len(cells) - 1:
                break
            eq = pool.id((tag, gname, "eq", idx))
            # eq -> prev and P[cell] == Q[cell]
            if prev is not None:
                cls.append([-eq, prev])
            for v in range(1, nlab):
                cls.append([-eq, -geP[r, c, v], geQ[r, c, v]])
                cls.append([-eq, geP[r, c, v], -geQ[r, c, v]])
            # prev and equal -> eq  (needed so later cells are constrained)
            # equality as conjunction over v; encode: prev & (forall v: geP==geQ) -> eq
            d = []
            for v in range(1, nlab):
                dv = pool.id((tag, gname, "neq", idx, v))
                d.append(dv)
                # dv <-> (geP xor geQ); without "->" eq could be left false freely
                cls.append([dv, -geP[r, c, v], geQ[r, c, v]])
                cls.append([dv, geP[r, c, v], -geQ[r, c, v]])
                cls.append([-dv, geP[r, c, v], geQ[r, c, v]])
                cls.append([-dv, -geP[r, c, v], -geQ[r, c, v]])
            cls.append(([] if prev is None else [-prev]) + d + [eq])
            prev = eq
    return [g[0] for g in gens]
