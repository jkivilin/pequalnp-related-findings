#!/usr/bin/env python3
"""Project 149, part 2: a model of the degree-4 construction (my reading of post 20339147)
and of the game step.  Length-6 equality paths are contracted to single edges.

Base: a cubic graph B.  At v the nine zero-sum triples over F3 on the incident edges, plus
a dummy.  Conflict groups: ('E', e) across a base edge (a_e + b_e != c_e), ('C', v) ordered
pairs of distinct real labels, ('D', v) dummy against a real label.  The root and every
spin own a spine with one slot per eligible (group, role); each slot carries a complete
ternary tree addressed by the free digits of the two labels (unused leaves included); the
helper of a conflict is joined to the addressed leaf at the root and at both spins.

M1  K4: sizes, maximum degree 4, connected, supports of at most two base vertices; the
    number of vertices once paths are restored.
M2  K4: a translation (zero-sum shift at every base vertex) is an isomorphism from the graph
    with twist c onto the graph with twist c + boundary(shift); it preserves supports.
M3  K4: the graphs with twist 0 and with a unit twist on e differ only inside the vertices
    of support exactly e.
M4  K4, K_(3,3), prism: the number of independent sets of the conflict graph with dummies
    is odd for twist 0 and even for a unit twist (exact count).
M5  Petersen base, bijective game with 2 pebbles: Duplicator plays the announced strategy
    (move the defect off S and U inside B - S; use that translation on support class U)
    against a Spoiler choosing random vertices, neighbours of pebbled vertices and vertices
    at the defect; after every move the pebbled pairs must form a partial isomorphism."""
import itertools, random, sys
from collections import deque
random.seed(1490)
LAB = [(a, b, (-a - b) % 3) for a in range(3) for b in range(3)]

class Model:
    def __init__(self, n, edges):
        self.n = n; self.E = [tuple(sorted(e)) for e in edges]
        self.inc = [[i for i, e in enumerate(self.E) if v in e] for v in range(n)]
        assert all(len(x) == 3 for x in self.inc)
        self.groups = [('E', i) for i in range(len(self.E))] + [('C', v) for v in range(n)] + [('D', v) for v in range(n)]
        self.gidx = {g: i for i, g in enumerate(self.groups)}
    def pos(self, v, e): return self.inc[v].index(e)
    def depth(self, g): return 2 if g[0] == 'D' else 4
    def gsupp(self, g): return frozenset(self.E[g[1]]) if g[0] == 'E' else frozenset([g[1]])
    def owner(self, g, role, addr):
        a = LAB[addr[0] * 3 + addr[1]]
        if g[0] == 'D': return (g[1], '*') if role == 0 else (g[1], a)
        b = LAB[addr[2] * 3 + addr[3]]
        if g[0] == 'C': return (g[1], a) if role == 0 else (g[1], b)
        v, w = self.E[g[1]]; return (v, a) if role == 0 else (w, b)
    def conflict(self, c, g, addr):
        a = LAB[addr[0] * 3 + addr[1]]
        if g[0] == 'D': return True
        b = LAB[addr[2] * 3 + addr[3]]
        if g[0] == 'C': return a != b
        v, w = self.E[g[1]]
        return (a[self.pos(v, g[1])] + b[self.pos(w, g[1])]) % 3 != c[g[1]]
    def slots(self, v, a):
        if a == '*': return [(('D', v), 0)]
        out = [(('E', e), 0 if self.E[e][0] == v else 1) for e in self.inc[v]]
        return out + [(('C', v), 0), (('C', v), 1), (('D', v), 1)]
    def nbrs(self, c, x):
        t = x[0]
        if t == 'z': return [('zl',), ('rs', self.groups[0])]
        if t == 'zl': return [('z',)]
        if t == 'rs':
            i = self.gidx[x[1]]; out = [('z',) if i == 0 else ('rs', self.groups[i - 1]), ('rt', x[1], ())]
            if i + 1 < len(self.groups): out.append(('rs', self.groups[i + 1]))
            return out
        if t == 'rt':
            g, p = x[1], x[2]; out = [('rs', g) if not p else ('rt', g, p[:-1])]
            if len(p) < self.depth(g): out += [('rt', g, p + (d,)) for d in range(3)]
            elif self.conflict(c, g, p): out.append(('h', g, p))
            return out
        if t == 's': return [('ss', x[1], x[2]) + self.slots(x[1], x[2])[0]]
        if t == 'ss':
            v, a, g, role = x[1:]; sl = self.slots(v, a); i = sl.index((g, role))
            out = [('s', v, a) if i == 0 else ('ss', v, a) + sl[i - 1], ('st', v, a, g, role, ())]
            if i + 1 < len(sl): out.append(('ss', v, a) + sl[i + 1])
            return out
        if t == 'st':
            v, a, g, role, p = x[1:]; out = [('ss', v, a, g, role) if not p else ('st', v, a, g, role, p[:-1])]
            if len(p) < self.depth(g): out += [('st', v, a, g, role, p + (d,)) for d in range(3)]
            elif self.conflict(c, g, p) and self.owner(g, role, p) == (v, a): out.append(('h', g, p))
            return out
        if t == 'h':
            g, p = x[1], x[2]; out = [('rt', g, p)]
            for role in (0, 1):
                v, a = self.owner(g, role, p); out.append(('st', v, a, g, role, p))
            return out
    def exists(self, c, x): return x[0] != 'h' or self.conflict(c, x[1], x[2])
    def supp(self, x):
        t = x[0]
        if t in ('z', 'zl', 'rs'): return frozenset()
        if t in ('rt', 'h'): return self.gsupp(x[1])
        if t in ('s', 'ss'): return frozenset([x[1]])
        return self.gsupp(x[3]) | {x[1]}
    def vertices(self, c):
        out = [('z',), ('zl',)]
        def tree(prefix_fn, g):
            for L in range(self.depth(g) + 1):
                for p in itertools.product(range(3), repeat=L): out.append(prefix_fn(p))
        for g in self.groups:
            out.append(('rs', g)); tree(lambda p, g=g: ('rt', g, p), g)
            for p in itertools.product(range(3), repeat=self.depth(g)):
                if self.conflict(c, g, p): out.append(('h', g, p))
        for v in range(self.n):
            for a in LAB + ['*']:
                out.append(('s', v, a))
                for g, role in self.slots(v, a):
                    out.append(('ss', v, a, g, role)); tree(lambda p, g=g, role=role: ('st', v, a, g, role, p), g)
        return out
    # ---- translations ----
    def gshift(self, tau, g):
        if g[0] == 'E':
            v, w = self.E[g[1]]; return (tau[v][0], tau[v][1], tau[w][0], tau[w][1])
        s = tau[g[1]]; return (s[0], s[1], s[0], s[1]) if g[0] == 'C' else (s[0], s[1])
    def tmap(self, tau, x):
        t = x[0]
        sh = lambda g, p: tuple((d + s) % 3 for d, s in zip(p, self.gshift(tau, g)))
        la = lambda v, a: a if a == '*' else tuple((i + j) % 3 for i, j in zip(a, tau[v]))
        if t in ('z', 'zl', 'rs'): return x
        if t in ('rt', 'h'): return (t, x[1], sh(x[1], x[2]))
        if t == 's': return ('s', x[1], la(x[1], x[2]))
        if t == 'ss': return ('ss', x[1], la(x[1], x[2]), x[3], x[4])
        return ('st', x[1], la(x[1], x[2]), x[3], x[4], sh(x[3], x[5]))
    def boundary(self, tau):
        return [(tau[v][self.pos(v, i)] + tau[w][self.pos(w, i)]) % 3 for i, (v, w) in enumerate(self.E)]

def rand_tau(n):
    out = []
    for _ in range(n):
        a, b = random.randrange(3), random.randrange(3); out.append((a, b, (-a - b) % 3))
    return out

K4 = Model(4, [(a, b) for a in range(4) for b in range(a + 1, 4)])
print("M1")
c0 = [0] * 6; V0 = K4.vertices(c0); S0 = set(V0); assert len(S0) == len(V0)
N0 = {x: K4.nbrs(c0, x) for x in V0}
assert all(y in S0 and x in N0[y] for x in V0 for y in N0[x])
maxdeg = max(len(v) for v in N0.values())
seen = {('z',)}; st = [('z',)]
while st:
    u = st.pop()
    for w in N0[u]:
        if w not in seen: seen.add(w); st.append(w)
nedges = sum(len(v) for v in N0.values()) // 2
direct = sum(1 for x in V0 if x[0] == 'h') * 3 + 1                       # helper-leaf edges and the leaf at the root
restored = len(V0) + 5 * (nedges - direct)
print(f"  K4, twist 0: {len(V0)} vertices and {nedges} edges with paths contracted; maximum degree {maxdeg}; connected: {len(seen) == len(V0)}; "
      f"largest support {max(len(K4.supp(x)) for x in V0)}; with length-6 paths restored: {restored} vertices (the post reports 143,226)")
assert maxdeg == 4 and len(seen) == len(V0) and max(len(K4.supp(x)) for x in V0) <= 2

print("M2")
for trial in range(6):
    c = [random.randrange(3) for _ in range(6)]; tau = rand_tau(4); d = K4.boundary(tau)
    c2 = [(i + j) % 3 for i, j in zip(c, d)]
    V = K4.vertices(c); W = set(K4.vertices(c2)); img = {x: K4.tmap(tau, x) for x in V}
    assert set(img.values()) == W and len(W) == len(V)
    for x in V:
        assert K4.supp(img[x]) == K4.supp(x)
        assert {img[y] for y in K4.nbrs(c, x)} == set(K4.nbrs(c2, img[x]))
        if not any(tau[v] != (0, 0, 0) for v in K4.supp(x)): assert img[x] == x
print("  6 random twists and translations on K4: bijection onto the graph with twist c + boundary, adjacency and supports preserved, "
      "vertices with support off the shifted base vertices fixed")

print("M3")
for e in range(6):
    c1 = [0] * 6; c1[e] = 1; V1 = set(K4.vertices(c1)); se = frozenset(K4.E[e])
    assert all(K4.supp(x) == se for x in S0 ^ V1)
    for x in S0 & V1:
        if set(K4.nbrs(c0, x)) != set(K4.nbrs(c1, x)): assert K4.supp(x) == se
print("  for each of the 6 edges e of K4: twist 0 and unit twist on e give the same vertices and adjacencies outside support exactly e")

print("M4")
def is_count(M, c):
    """exact number of independent sets of the conflict graph (cliques of nine labels plus a dummy per base vertex)"""
    total = 0; n = M.n; opts = LAB + ['*', None]
    def rec(v, chosen):
        nonlocal total
        if v == n: total += 1; return
        for a in opts:
            ok = True
            if a not in ('*', None):
                for e in M.inc[v]:
                    w = M.E[e][0] if M.E[e][1] == v else M.E[e][1]
                    if w < v and chosen[w] not in ('*', None) and (a[M.pos(v, e)] + chosen[w][M.pos(w, e)]) % 3 != c[e]: ok = False; break
            if ok: rec(v + 1, chosen + [a])
    rec(0, []); return total
bases = {"K4": K4, "K_(3,3)": Model(6, [(a, 3 + b) for a in range(3) for b in range(3)]),
         "prism": Model(6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)])}
for name, M in bases.items():
    z = is_count(M, [0] * len(M.E)); c1 = [0] * len(M.E); c1[0] = 1; o = is_count(M, c1)
    beta = len(M.E) - M.n + 1
    print(f"  {name}: independent sets with twist 0: {z} (odd: {z % 2 == 1}); unit twist: {o} (even: {o % 2 == 0}); difference {z - o} = 3^{beta}: {z - o == 3 ** beta}")
    assert z % 2 == 1 and o % 2 == 0 and z - o == 3 ** beta

print("M5")
pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
P = Model(10, pet); m = len(P.E); e0 = 0
cz = [0] * m; cone = [0] * m; cone[e0] = 1
def rand_vertex(M, c):
    while True:
        t = random.choice(['z', 'rs', 'rt', 's', 'ss', 'st', 'st', 'h', 'h'])
        if t == 'z': return ('z',)
        g = random.choice(M.groups)
        if t == 'rs': return ('rs', g)
        p = tuple(random.randrange(3) for _ in range(random.randint(0, M.depth(g))))
        if t == 'rt': return ('rt', g, p)
        v = random.randrange(M.n); a = random.choice(LAB + ['*'])
        if t == 's': return ('s', v, a)
        g, role = random.choice(M.slots(v, a))
        if t == 'ss': return ('ss', v, a, g, role)
        p = tuple(random.randrange(3) for _ in range(random.randint(0, M.depth(g))))
        if t == 'st': return ('st', v, a, g, role, p)
        p = tuple(random.randrange(3) for _ in range(M.depth(g)))
        if M.conflict(c, g, p): return ('h', g, p)
def move_defect(M, tau, e, blocked, avoid):
    """breadth-first search over base edges, pivoting only at base vertices outside `blocked`; goal: an edge off `avoid`"""
    prev = {e: None}; dq = deque([e]); goal = None
    while dq:
        f = dq.popleft()
        if not (set(M.E[f]) & avoid): goal = f; break
        for p in M.E[f]:
            if p in blocked: continue
            for f2 in M.inc[p]:
                if f2 not in prev: prev[f2] = (f, p); dq.append(f2)
    if goal is None: return None
    tau = [list(s) for s in tau]; f = goal
    while prev[f] is not None:
        f1, p = prev[f]                                   # defect moved from f1 to f through p
        tau[p][M.pos(p, f1)] = (tau[p][M.pos(p, f1)] + 1) % 3
        tau[p][M.pos(p, f)] = (tau[p][M.pos(p, f)] - 1) % 3
        f = f1
    return [tuple(s) for s in tau], goal
K = 2; moves = 0; stuck = 0
for game in range(40):
    tau = [(0, 0, 0)] * P.n; e = e0; peb = [None] * K
    for step in range(60):
        i = random.randrange(K); peb[i] = None
        Sm = set().union(*[P.supp(x) for x, _ in filter(None, peb)]) if any(peb) else set()
        r = random.random(); others = [x for x, _ in filter(None, peb)]
        if r < 0.4 and others: x = random.choice(P.nbrs(cz, random.choice(others)))
        elif r < 0.6:
            f = random.choice([e, e0]); g = ('E', f)
            while True:
                p = tuple(random.randrange(3) for _ in range(4))
                if P.conflict(cz, g, p): break
            x = random.choice([('h', g, p), ('rt', g, p), ('st',) + P.owner(g, 0, p) + (g, 0, p)])
        else: x = rand_vertex(P, cz)
        U = P.supp(x)
        res = move_defect(P, tau, e, Sm, Sm | U)
        if res is None: stuck += 1; break
        tau, e = res
        target = [0] * m; target[e] = 1
        assert [(a + b) % 3 for a, b in zip(target, P.boundary(tau))] == cone       # tau: twist 1_e -> twist 1_e0
        y = P.tmap(tau, x); assert P.exists(cone, y) and P.supp(y) == U
        for (x2, y2) in filter(None, peb): assert P.tmap(tau, x2) == y2             # shifts on S unchanged
        peb[i] = (x, y); moves += 1
        pairs = [q for q in peb if q]
        for (xa, ya) in pairs:
            for (xb, yb) in pairs:
                assert (xa == xb) == (ya == yb)
                assert (xb in P.nbrs(cz, xa)) == (yb in P.nbrs(cone, ya))
print(f"  Petersen base, {K} pebbles, 40 games: {moves} moves, partial isomorphism between twist 0 and unit twist kept after every move; "
      f"games where the defect could not be moved: {stuck}")
assert stuck == 0
