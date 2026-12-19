"""All graphs on n vertices up to isomorphism, n = 5, 6, 7, by vertex extension with an
isomorphism test (invariant bucket + backtracking). Output job lines for glue.py with a = 2 and
B = upper shadow (triples containing an edge). Counts are asserted: 34, 156, 1044."""
import sys
from itertools import combinations

def adj_of(n, edges):
    A = [0] * n
    for (u, v) in edges:
        A[u] |= 1 << v; A[v] |= 1 << u
    return A

def invariant(n, A):
    deg = [bin(a).count("1") for a in A]
    tri = [sum(1 for u in range(n) for w in range(u + 1, n)
               if (A[v] >> u) & 1 and (A[v] >> w) & 1 and (A[u] >> w) & 1) for v in range(n)]
    key = sorted((deg[v], tri[v], tuple(sorted(deg[u] for u in range(n) if (A[v] >> u) & 1)))
                 for v in range(n))
    return tuple(key), deg, tri

def iso(n, A, B, da, ta, db, tb):
    perm = [-1] * n; used = [False] * n
    def bt(v):
        if v == n:
            return True
        for w in range(n):
            if used[w] or da[v] != db[w] or ta[v] != tb[w]:
                continue
            ok = True
            for u in range(v):
                if ((A[v] >> u) & 1) != ((B[w] >> perm[u]) & 1):
                    ok = False; break
            if ok:
                perm[v] = w; used[w] = True
                if bt(v + 1):
                    return True
                used[w] = False
        return False
    return bt(0)

def extend(n, graphs):
    """graphs on n vertices (edge lists) -> graphs on n + 1 vertices up to isomorphism."""
    buckets = {}; out = []
    for E in graphs:
        for mask in range(1 << n):
            E2 = E + [(u, n) for u in range(n) if (mask >> u) & 1]
            A = adj_of(n + 1, E2)
            key, d, t = invariant(n + 1, A)
            lst = buckets.setdefault(key, [])
            if any(iso(n + 1, A, B, d, t, d2, t2) for (B, d2, t2) in lst):
                continue
            lst.append((A, d, t)); out.append(E2)
    return out

def main():
    N = int(sys.argv[1])
    graphs = [[]]            # one vertex
    for n in range(1, N):
        graphs = extend(n, graphs)
    assert len(graphs) == {5: 34, 6: 156, 7: 1044}[N], len(graphs)
    sl = lambda w: [t for t in range(1 << N) if bin(t).count("1") == w]
    sa, sb = sl(2), sl(3)
    ia = {p: r for r, p in enumerate(sa)}; ib = {p: r for r, p in enumerate(sb)}
    for k, E in enumerate(sorted(graphs, key=lambda e: (len(e), e))):
        AS = [(1 << u) | (1 << v) for (u, v) in E]
        BS = [q for q in sb if any(p & q == p for p in AS)]
        ah = format(sum(1 << ia[p] for p in AS), "x"); bh = format(sum(1 << ib[q] for q in BS), "x")
        print(f"{N} 2 G{N}_{k:04d} {ah} {bh}")

main()
