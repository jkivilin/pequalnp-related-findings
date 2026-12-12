#!/usr/bin/env python3
"""Project 149, part 1: the gadgets of the parity-of-mod-3-cuts reduction, exactly.

P(G) = parity of the number of distinct cuts of G whose size is divisible by 3.
All cut counts are done in R = GF(2)[x]/(x^3 - 1) (parities of the three residue classes),
which does not use F4; F4 = R/(1 + x + x^2) is used only where the post uses it.

C1  F4 identities: helper sum = OR; T^2 = w I, T^6 = I, T^7 = T for T = [[1, w], [w, 1]].
C2  Path polynomials: the transfer-matrix count over R agrees with explicit enumeration.
C3  P(G) = parity of the number of independent sets of F, for the graph G built from F
    (root, leaf at the root, a helper per edge): brute force, cuts counted as edge sets.
C4  The same after splitting to maximum degree 3 with length-6 equality paths, and with
    helper edges replaced by paths of length 7; bipartite, connected, degree <= 3 checked.
C5  Characteristic two: the unsigned number of independent sets of the clause graph has
    the parity of the number of satisfying assignments.
C6  Odd-order automorphisms: in a connected graph of maximum degree 3 no nontrivial
    automorphism of odd order fixes two adjacent vertices (exhaustive over the graphs
    invariant under a 3-cycle (n <= 8), two 3-cycles (n <= 9), a 5-cycle (n <= 8))."""
import itertools, random
random.seed(149)

# ---- R = GF(2)[x]/(x^3-1): 3-bit masks ----
RM = [[0] * 8 for _ in range(8)]
for a in range(8):
    for b in range(8):
        r = 0
        for i in range(3):
            for j in range(3):
                if (a >> i) & 1 and (b >> j) & 1: r ^= 1 << ((i + j) % 3)
        RM[a][b] = r
def path_poly(L):
    """(p, q): parities of interior assignments of a path of length L, by crossings mod 3, ends equal / different"""
    p, q = 1, 0
    for _ in range(L): p, q = p ^ RM[q][2], RM[p][2] ^ q          # multiply by [[1, x], [x, 1]]
    return p, q
# ---- F4: 0, 1, w = 2, w^2 = 3 ----
def f4mul(a, b):
    if a == 0 or b == 0: return 0
    lg = {1: 0, 2: 1, 3: 2}; ex = [1, 2, 3]
    return ex[(lg[a] + lg[b]) % 3]
def wpow(k): return [1, 2, 3][k % 3]

print("C1")
for xu in (0, 1):
    for xv in (0, 1):
        s = 0
        for t in (0, 1): s ^= wpow(t + (t ^ xu) + (t ^ xv))
        assert s == (xu | xv)
def mm(A, B): return [[f4mul(A[i][0], B[0][j]) ^ f4mul(A[i][1], B[1][j]) for j in range(2)] for i in range(2)]
T = [[1, 2], [2, 1]]; T2 = mm(T, T); T6 = mm(mm(T2, T2), T2)
assert T2 == [[2, 0], [0, 2]] and T6 == [[1, 0], [0, 1]] and mm(T6, T) == T
print("  helper sum = x_u OR x_v on all four inputs; T^2 = w I; T^6 = I; T^7 = T")

def explicit(nv, edges):
    """parities of cuts by size mod 3 (as an R element), cuts as distinct edge sets; also the count of distinct cuts"""
    seen = set(); r = 0
    for m in range(1 << (nv - 1)):
        x = m << 1
        cut = frozenset(i for i, (a, b) in enumerate(edges) if ((x >> a) ^ (x >> b)) & 1)
        if cut in seen: continue
        seen.add(cut); r ^= 1 << (len(cut) % 3)
    return r, len(seen)
def expand(nv, ledges):
    edges = []; n = nv
    for a, b, L in ledges:
        prev = a
        for _ in range(L - 1): edges.append((prev, n)); prev = n; n += 1
        edges.append((prev, b))
    return n, edges
def by_paths(nv, ledges):
    polys = [path_poly(L) for _, _, L in ledges]; r = 0
    for m in range(1 << (nv - 1)):
        x = m << 1; w = 1
        for (a, b, L), (p, q) in zip(ledges, polys):
            w = RM[w][q if ((x >> a) ^ (x >> b)) & 1 else p]
            if not w: break
        r ^= w
    return r

print("C2")
cnt = 0
for trial in range(40):
    nv = random.randint(2, 4)
    tree = [(i, random.randrange(i), random.choice((1, 2, 3, 6, 7))) for i in range(1, nv)]
    extra = [(a, b, random.choice((1, 2, 4, 6))) for a in range(nv) for b in range(a + 1, nv) if random.random() < 0.3]
    le = tree + extra
    n, ed = expand(nv, le)
    if n > 17: continue
    assert explicit(n, ed)[0] == by_paths(nv, le); cnt += 1
print(f"  {cnt} random graphs with paths: the count over R by transfer matrices equals explicit enumeration of cuts")

def is_parity(nF, FE):
    c = 0
    for m in range(1 << nF):
        if all(not ((m >> a) & 1 and (m >> b) & 1) for a, b in FE): c += 1
    return c & 1
def build_star(nF, FE):
    # 0 = root z, 1 = leaf, 2.. = vertices of F, then helpers
    edges = [(0, 1)]; n = 2 + nF
    for a, b in FE:
        edges += [(n, 0), (n, 2 + a), (n, 2 + b)]; n += 1
    return n, edges
def build_split(nF, FE, Lh):
    """max degree 3: every attachment gets its own copy; copies of one vertex chained by length-6 paths"""
    n = 0; le = []
    def chain(k):
        nonlocal n
        cs = list(range(n, n + k)); n += k
        for i in range(k - 1): le.append((cs[i], cs[i + 1], 6))
        return cs
    deg = [sum(1 for e in FE if v in e) for v in range(nF)]
    zc = chain(len(FE) + 1); vc = [chain(d) for d in deg]; used = [0] * nF
    leaf = n; n += 1; le.append((zc[-1], leaf, 1))
    for i, (a, b) in enumerate(FE):
        h = n; n += 1
        le.append((h, zc[i], Lh)); le.append((h, vc[a][used[a]], Lh)); le.append((h, vc[b][used[b]], Lh))
        used[a] += 1; used[b] += 1
    return n, le
def props(nv, ledges):
    n, ed = expand(nv, ledges)
    adj = [[] for _ in range(n)]
    for a, b in ed: adj[a].append(b); adj[b].append(a)
    col = [-1] * n; col[0] = 0; st = [0]; bip = True
    while st:
        u = st.pop()
        for w in adj[u]:
            if col[w] < 0: col[w] = 1 - col[u]; st.append(w)
            elif col[w] == col[u]: bip = False
    return max(map(len, adj)), bip, all(c >= 0 for c in col), n

print("C3 / C4")
c3 = c4 = 0; maxn = 0
for trial in range(400):
    nF = random.randint(2, 5)
    FE = [(a, b) for a in range(nF) for b in range(a + 1, nF) if random.random() < 0.5]
    if not FE or any(all(v not in e for e in FE) for v in range(nF)): continue           # F without isolated vertices
    want = is_parity(nF, FE)
    n, ed = build_star(nF, FE)
    if n <= 16:
        r, ncuts = explicit(n, ed)
        assert ncuts == 2 ** (n - 1)                       # connected: distinct shores give distinct cuts
        assert (r & 1) == want
        assert bin(r).count("1") % 2 == 0                  # the three parities sum to zero
        assert (((r >> 1) ^ (r >> 2)) & 1) == want         # coefficient of w after x -> w
        c3 += 1
    if len(FE) <= 4:
        for Lh in (1, 7):
            nv, le = build_split(nF, FE, Lh)
            d, bip, conn, n = props(nv, le)
            assert d <= 3 and bip and conn
            assert (by_paths(nv, le) & 1) == want
            maxn = max(maxn, n); c4 += 1
print(f"  {c3} graphs F (up to 5 vertices): P(G) = parity of independent sets of F, by enumeration of all cuts; "
      f"the three parities sum to 0 and the coefficient of w is P")
print(f"  {c4} split graphs (maximum degree 3, bipartite, connected, up to {maxn} vertices; helper edges of length 1 and 7): P = the same parity")

print("C5")
cnt = 0
for trial in range(300):
    nv = random.randint(1, 4); ncl = random.randint(0, 4)
    clauses = [[(random.randrange(nv), random.randrange(2)) for _ in range(random.randint(1, 3))] for _ in range(ncl)]
    verts = [("val", v, b) for v in range(nv) for b in (0, 1)] + [("auxv", v) for v in range(nv)] + [("auxc", j) for j in range(ncl)]
    adj = set()
    def con(a, b): adj.add((a, b)); adj.add((b, a))
    for v in range(nv):
        con(("val", v, 0), ("val", v, 1)); con(("auxv", v), ("val", v, 0)); con(("auxv", v), ("val", v, 1))
    for j, cl in enumerate(clauses):
        for (v, b) in cl: con(("auxc", j), ("val", v, b))
    total = 0
    for mask in range(1 << len(verts)):
        S = [verts[i] for i in range(len(verts)) if (mask >> i) & 1]
        if any((a, b) in adj for a in S for b in S): continue
        total += 1
    sat = sum(1 for asg in itertools.product((0, 1), repeat=nv) if all(any(asg[v] == b for v, b in cl) for cl in clauses))
    assert total % 2 == sat % 2; cnt += 1
print(f"  {cnt} random small formulas: (number of independent sets of the clause graph) = (number of satisfying assignments) mod 2")

print("C6")
def invariant_graphs(n, perm):
    pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
    seen = set(); orbits = []
    for p in pairs:
        if p in seen: continue
        o = []; q = p
        while q not in seen:
            seen.add(q); o.append(q); q = tuple(sorted((perm[q[0]], perm[q[1]])))
        orbits.append(o)
    fixed = [v for v in range(n) if perm[v] == v]
    tested = bad = 0
    for m in range(1 << len(orbits)):
        deg = [0] * n; ed = []; ok = True
        for i, o in enumerate(orbits):
            if (m >> i) & 1:
                for a, b in o:
                    deg[a] += 1; deg[b] += 1; ed.append((a, b))
                if max(deg) > 3: ok = False; break
        if not ok: continue
        par = list(range(n))
        def find(u):
            while par[u] != u: par[u] = par[par[u]]; u = par[u]
            return u
        for a, b in ed: par[find(a)] = find(b)
        if len({find(u) for u in range(n)}) > 1: continue
        tested += 1
        if any(a in fixed and b in fixed for a, b in ed): bad += 1
    return tested, bad
tot = 0
for n, cyc in [(5, [3]), (6, [3]), (7, [3]), (8, [3]), (8, [3, 3]), (9, [3, 3]), (7, [5]), (8, [5])]:
    perm = list(range(n)); at = 0
    for L in cyc:
        for i in range(L): perm[at + i] = at + (i + 1) % L
        at += L
    t, b = invariant_graphs(n, perm); tot += t
    assert b == 0
    print(f"  n = {n}, cycle type {cyc}: {t} connected invariant graphs of maximum degree 3, none with two adjacent fixed vertices")
