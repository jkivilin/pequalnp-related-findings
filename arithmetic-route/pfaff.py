#!/usr/bin/env python3
"""Checks for project 148 (codeword-sum polynomial of ker H in characteristic two).

W(H) = sum over c in ker H of prod_i X_(i, c_i).
F1 (symbolic, exact over GF(2)).  For small graphs (columns of weight 2; rows = vertices):
    the sum over perfect matchings of the port graph (two ports per edge joined with weight
    X_(e,0); the ports at a vertex form a clique; one port per edge carries X_(e,1), the other
    1; a clique edge weighs the product of its two port factors) equals W as a polynomial
    over GF(2).  Includes K4, K5 minus edges, K_(3,3) minus edges, multigraphs.
F2 (numerical over GF(2^16), random points; an identity failing would be detected with
    probability about 1 - 2^-10 per trial).  det of the port matrix = W^2 for: K5, K_(3,3),
    the Petersen graph, random multigraphs; and for random H with columns of weight 0, 1, 2
    (weight-1 columns joined to an added parity row; weight-0 columns factored out).
F3.  Exceptional columns: for random H with k columns of weight 3, W equals the sum over the
    2^k settings of those bits of (their weights) times the square root of the determinant
    of the port matrix with the induced syndrome, realised by forced edges to an extra
    vertex.
F4.  The elimination matrix: J + t(A - J) at t = 0 is J, the perfect matching along cross
    edges, with Pfaffian 1; the number of perfect matchings of a clique on 2j points,
    (2j-1)!!, is odd for j <= 12."""
import itertools, random

# ---- GF(2^16) ----
MOD = 0x1100B
EXP = [0] * (2 * 65535 + 2); LOG = [0] * 65536
x = 1
for i in range(65535):
    EXP[i] = x; LOG[x] = i
    x <<= 1
    if x & 0x10000: x ^= MOD
for i in range(65535, 2 * 65535 + 2): EXP[i] = EXP[i - 65535]
def mul(a, b): return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]
def inv(a): return EXP[65535 - LOG[a]]
def sqrt(a):
    for _ in range(15): a = mul(a, a)
    return a
def det(Mx):
    n = len(Mx); Mx = [r[:] for r in Mx]; d = 1
    for c in range(n):
        p = next((i for i in range(c, n) if Mx[i][c]), None)
        if p is None: return 0
        Mx[c], Mx[p] = Mx[p], Mx[c]
        d = mul(d, Mx[c][c]); iv = inv(Mx[c][c])
        for i in range(c + 1, n):
            if Mx[i][c]:
                f = mul(Mx[i][c], iv)
                Mx[i] = [a ^ mul(f, b) for a, b in zip(Mx[i], Mx[c])]
    return d

def port_matrix(edges, X0, X1):
    """edges: list of (u, v); returns the symmetric port matrix over GF(2^16)"""
    m = len(edges); n = 2 * m
    A = [[0] * n for _ in range(n)]
    fac = [X1[e] if p == 0 else 1 for e in range(m) for p in range(2)]
    vert = [edges[e][p] for e in range(m) for p in range(2)]
    for e in range(m):
        A[2 * e][2 * e + 1] = A[2 * e + 1][2 * e] = X0[e]
    for a in range(n):
        for b in range(a + 1, n):
            if a // 2 != b // 2 and vert[a] == vert[b]:
                A[a][b] = A[b][a] = mul(fac[a], fac[b])
    return A
def W_graph_value(edges, nv, X0, X1, rhs=None):
    """sum over edge sets with prescribed vertex parities (default all even)"""
    rhs = rhs or [0] * nv; m = len(edges); tot = 0
    for c in range(1 << m):
        deg = [0] * nv
        for e in range(m):
            if (c >> e) & 1: deg[edges[e][0]] ^= 1; deg[edges[e][1]] ^= 1
        if deg == rhs:
            w = 1
            for e in range(m): w = mul(w, X1[e] if (c >> e) & 1 else X0[e])
            tot ^= w
    return tot

print("F1")
def matchings(vs):
    if not vs: yield []; return
    a = vs[0]
    for i in range(1, len(vs)):
        for rest in matchings(vs[1:i] + vs[i + 1:]): yield [(a, vs[i])] + rest
def symbolic(edges, nv):
    m = len(edges)
    Wp = set()
    for c in range(1 << m):
        deg = [0] * nv
        for e in range(m):
            if (c >> e) & 1: deg[edges[e][0]] ^= 1; deg[edges[e][1]] ^= 1
        if not any(deg): Wp ^= {frozenset((e, (c >> e) & 1) for e in range(m))}
    vert = [edges[e][p] for e in range(m) for p in range(2)]
    Hf = set()
    for M in matchings(list(range(2 * m))):
        mono = []; ok = True
        for a, b in M:
            if a // 2 == b // 2: mono.append((a // 2, 0))
            elif vert[a] == vert[b]:
                for p in (a, b):
                    if p % 2 == 0: mono.append((p // 2, 1))
            else: ok = False; break
        if ok: Hf ^= {frozenset(mono)}
    return Wp == Hf, len(Wp)
cases = {"triangle": ([(0, 1), (1, 2), (2, 0)], 3), "K4": ([(a, b) for a in range(4) for b in range(a + 1, 4)], 4),
         "double edge + triangle": ([(0, 1), (0, 1), (1, 2), (2, 0)], 3),
         "theta (3 parallel paths)": ([(0, 1), (0, 2), (2, 1), (0, 3), (3, 1)], 4),
         "K_(3,3) minus 3 edges": ([(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 3)], 6),
         "K5 minus 4 edges": ([(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 0)], 5)}
for name, (ed, nv) in cases.items():
    ok, terms = symbolic(ed, nv)
    print(f"  {name}: {len(ed)} edges, W has {terms} terms; matching sum over GF(2) equals W: {ok}")
    assert ok

print("F2")
random.seed(1)
def rnd(): return random.randrange(1, 65536)
petersen = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
graphs = {"K5": ([(a, b) for a in range(5) for b in range(a + 1, 5)], 5),
          "K_(3,3)": ([(a, 3 + b) for a in range(3) for b in range(3)], 6), "Petersen": (petersen, 10)}
for name, (ed, nv) in graphs.items():
    for trial in range(5):
        X0 = [rnd() for _ in ed]; X1 = [rnd() for _ in ed]
        w = W_graph_value(ed, nv, X0, X1)
        assert det(port_matrix(ed, X0, X1)) == mul(w, w)
    print(f"  {name} (nonplanar, {len(ed)} edges): det(port matrix) = W^2 at 5 random points")
cnt = 0
for trial in range(200):
    rows = random.randint(2, 5); mcol = random.randint(2, 10)
    cols = []
    for _ in range(mcol):
        wgt = random.choice((0, 1, 2, 2, 2))
        cols.append(sorted(random.sample(range(rows), wgt)))
    X0 = [rnd() for _ in cols]; X1 = [rnd() for _ in cols]
    brute = 0
    for c in range(1 << mcol):
        syn = [0] * rows
        for i in range(mcol):
            if (c >> i) & 1:
                for rr in cols[i]: syn[rr] ^= 1
        if not any(syn):
            w = 1
            for i in range(mcol): w = mul(w, X1[i] if (c >> i) & 1 else X0[i])
            brute ^= w
    free = 1; edges = []; e0 = []; e1 = []
    for i, col in enumerate(cols):
        if len(col) == 0: free = mul(free, X0[i] ^ X1[i])
        else:
            edges.append((col[0], col[1] if len(col) == 2 else rows)); e0.append(X0[i]); e1.append(X1[i])
    d = det(port_matrix(edges, e0, e1)) if edges else 1
    assert mul(mul(free, free), d) == mul(brute, brute); cnt += 1
print(f"  {cnt} random matrices with column weights 0, 1, 2 (up to 5 rows, 10 columns): (free factors)^2 * det = W^2")

print("F3")
cnt = 0
for trial in range(60):
    rows = random.randint(3, 5); m2 = random.randint(3, 8); k = random.randint(1, 3)
    cols2 = [sorted(random.sample(range(rows), 2)) for _ in range(m2)]
    cols3 = [sorted(random.sample(range(rows), 3)) for _ in range(k)]
    X0 = [rnd() for _ in range(m2 + k)]; X1 = [rnd() for _ in range(m2 + k)]
    allc = cols2 + cols3; brute = 0
    for c in range(1 << (m2 + k)):
        syn = [0] * rows
        for i in range(m2 + k):
            if (c >> i) & 1:
                for rr in allc[i]: syn[rr] ^= 1
        if not any(syn):
            w = 1
            for i in range(m2 + k): w = mul(w, X1[i] if (c >> i) & 1 else X0[i])
            brute ^= w
    total = 0
    for a in range(1 << k):
        syn = [0] * rows; coef = 1
        for i in range(k):
            coef = mul(coef, X1[m2 + i] if (a >> i) & 1 else X0[m2 + i])
            if (a >> i) & 1:
                for rr in cols3[i]: syn[rr] ^= 1
        if sum(syn) % 2: continue                               # odd total syndrome: no solutions
        z = rows                                                # extra vertex, forced edges with weights (0, 1)
        edges = [tuple(c) for c in cols2] + [(z, v) for v in range(rows) if syn[v]]
        e0 = X0[:m2] + [0] * sum(syn); e1 = X1[:m2] + [1] * sum(syn)
        total ^= mul(coef, sqrt(det(port_matrix(edges, e0, e1))))
    assert total == brute; cnt += 1
print(f"  {cnt} random matrices with k = 1..3 columns of weight 3: W = sum over 2^k settings of sqrt(det) with forced edges")

print("F4")
odd = all((lambda j: __import__('math').prod(range(1, 2 * j, 2)) % 2 == 1)(j) for j in range(1, 13))
print(f"  (2j-1)!! odd for j <= 12: {odd}; at t = 0 the matrix J pairs the two ports of each edge, det J = 1")

print("F5  (other characteristics: the activity -1 auxiliaries, over the integers)")
# value vertices T_v, F_v adjacent; an auxiliary of activity -1 adjacent to both; one auxiliary of activity -1 per
# clause adjacent to the value vertices of its satisfying literals.  The weighted count of independent sets
# with all value-vertex activities 1 must equal the number of satisfying assignments.
random.seed(4); cnt = 0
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
        total += (-1) ** sum(1 for a in S if a[0] != "val")
    sat = sum(1 for asg in itertools.product((0, 1), repeat=nv) if all(any(asg[v] == b for v, b in cl) for cl in clauses))
    assert total == sat; cnt += 1
print(f"  {cnt} random small CNFs: the signed independent-set count equals the number of satisfying assignments")
