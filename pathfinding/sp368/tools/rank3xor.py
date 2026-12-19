#!/usr/bin/env python3
"""Project 368, C4. Exact GF(2) ranks of random 3-XOR systems, raw and after peeling.

n variables, m = round(Delta*n) equations, each on 3 distinct variables chosen uniformly.
deficiency = n - rank = dimension of the solution space of the homogeneous system
           = log_2 of the number of classes of (Z/2)^E modulo the row space.
Peeling: repeatedly drop a variable of degree 0, or a variable of degree 1 together with its
equation. What is left is the 2-core (n_c variables, m_c equations); deficiency_c = n_c - rank_c.
Self-contained; run as  python3 -I rank3xor.py.  Fixed seeds; exact integer arithmetic."""
import random

def gf2_rank(rows):
    basis = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            b = basis.get(h)
            if b is None:
                basis[h] = r
                break
            r ^= b
    return len(basis)

def echelon(rows):
    basis = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            b = basis.get(h)
            if b is None:
                basis[h] = r
                break
            r ^= b
    return basis

def in_span(basis, r):
    while r:
        b = basis.get(r.bit_length() - 1)
        if b is None:
            return False
        r ^= b
    return True

def w_stats(n, eqs):
    """W = variables e whose unit vector lies in the row space; S_W = equations supported in W.
    Returns (|W|, number of equations in S_W, dependencies of S_W = |S_W| - rank S_W)."""
    basis = echelon(rows_of(eqs))
    W = [in_span(basis, 1 << e) for e in range(n)]
    sw = [e for e in eqs if all(W[v] for v in e)]
    return sum(W), len(sw), len(sw) - gf2_rank(rows_of(sw))

def rows_of(eqs):
    return [sum(1 << v for v in e) for e in eqs]

def peel(n, eqs):
    """Return (list of core variables, list of core equations)."""
    occ = [set() for _ in range(n)]
    for j, e in enumerate(eqs):
        for v in e:
            occ[v].add(j)
    alive_eq = [True] * len(eqs)
    alive_var = [True] * n
    stack = [v for v in range(n) if len(occ[v]) <= 1]
    while stack:
        v = stack.pop()
        if not alive_var[v]:
            continue
        alive_var[v] = False
        for j in list(occ[v]):
            if alive_eq[j]:
                alive_eq[j] = False
                for u in eqs[j]:
                    occ[u].discard(j)
                    if alive_var[u] and len(occ[u]) <= 1:
                        stack.append(u)
    core_vars = [v for v in range(n) if alive_var[v]]
    core_eqs = [e for j, e in enumerate(eqs) if alive_eq[j]]
    for e in core_eqs:
        assert all(alive_var[v] for v in e)
    return core_vars, core_eqs

def random_system(n, m, rng):
    return [tuple(rng.sample(range(n), 3)) for _ in range(m)]

def stats(n, eqs):
    r = gf2_rank(rows_of(eqs))
    cv, ce = peel(n, eqs)
    rc = gf2_rank(rows_of(ce))
    return dict(n=n, m=len(eqs), rank=r, defic=n - r, nc=len(cv), mc=len(ce), rankc=rc,
                deficc=len(cv) - rc, depc=len(ce) - rc)

def cubic_tseitin(nv, rng):
    """Incidence system of a random cubic multigraph without loops (configuration model):
    variables = edges, equations = vertices."""
    while True:
        pts = [v for v in range(nv) for _ in range(3)]
        rng.shuffle(pts)
        edges = [(pts[2 * i], pts[2 * i + 1]) for i in range(len(pts) // 2)]
        if all(a != b for a, b in edges):
            break
    inc = [[] for _ in range(nv)]
    for j, (a, b) in enumerate(edges):
        inc[a].append(j)
        inc[b].append(j)
    return len(edges), [tuple(x) for x in inc], edges

def components(nv, edges):
    p = list(range(nv))
    def f(x):
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x
    for a, b in edges:
        p[f(a)] = f(b)
    return len({f(v) for v in range(nv)})

def bridges(nv, edges):
    """Edges whose removal disconnects (brute force; small controls only)."""
    out = []
    base = components(nv, edges)
    for j in range(len(edges)):
        if components(nv, edges[:j] + edges[j + 1:]) > base:
            out.append(j)
    return out

def main():
    rng = random.Random(368)
    # controls
    assert gf2_rank([]) == 0
    s = stats(50, [])
    assert s["defic"] == 50 and s["nc"] == 0
    for nv in (20, 60, 200):
        ne, eqs, edges = cubic_tseitin(nv, rng)
        r = gf2_rank(rows_of(eqs))
        c = components(nv, edges)
        assert r == nv - c, (r, nv, c)            # rank of an incidence matrix over GF(2)
        assert ne - r == nv // 2 + c, (ne, r)     # edges - vertices + components
        cv, ce = peel(ne, eqs)
        assert len(cv) == ne and len(ce) == nv    # a cubic graph is its own 2-core
        assert w_stats(ne, eqs)[0] == sum(1 for e in bridges(nv, edges))  # W = bridges
    print("controls OK (empty system; cubic-graph incidence: deficiency = n_vertices/2 + components)")
    print()
    print("random 3-XOR, 5 samples per row; ranges min..max over samples")
    print("   n  Delta      m | defic=n-rank | core n_c      core m_c     | core defic  core deps(m_c-rank_c)")
    for n in (1000, 4000):
        for D in (0.5, 0.8, 0.9, 0.95, 1.0, 1.5, 2.0, 3.0, 4.3, 5.0):
            m = round(D * n)
            out = [stats(n, random_system(n, m, rng)) for _ in range(5)]
            def rg(k):
                a = [o[k] for o in out]
                return f"{min(a)}..{max(a)}"
            print(f"{n:>4} {D:>6} {m:>6} | {rg('defic'):>12} | {rg('nc'):>11} {rg('mc'):>12} | "
                  f"{rg('deficc'):>10}  {rg('depc'):>12}")
    print()
    print("W = {e : unit vector of e in the row space};  S_W = equations supported in W")
    print("   n  Delta | samples | min |W|/n_in_clauses  min deps(S_W)  cores rank-deficient")
    for n, reps in ((300, 400), (1000, 100), (4000, 3)):
        for D in (0.95, 1.0, 1.5, 2.0, 4.3, 5.0):
            m = round(D * n)
            mind, minw, bad = None, None, 0
            for _ in range(reps):
                eqs = random_system(n, m, rng)
                used = len({v for e in eqs for v in e})
                cv, ce = peel(n, eqs)
                if len(cv) - gf2_rank(rows_of(ce)) > 0:
                    bad += 1
                wn, swn, dep = w_stats(n, eqs)
                mind = dep if mind is None else min(mind, dep)
                frac = wn / used
                minw = frac if minw is None else min(minw, frac)
            print(f"{n:>4} {D:>6} | {reps:>7} | {minw:>22.4f} {mind:>14} {bad:>10}")
    print()
    print("ALL OK")

main()
