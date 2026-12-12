#!/usr/bin/env python3
"""Project 218 (post 20350580): exact small checks of the residual count by a tensor-network sweep.

Random circuits with arbitrary binary truth tables, trimmed to the output cone.  For each, reveal the first j
multiply-used vertices in topological order with random values of positive probability, plug them in as distinct
constant leaves, trim again, and then:
 W1  residual excess (sum of fanout - 1 over non-output vertices) <= original excess - (number revealed);
 W2  build the tensor network (wire indices, gate relations, all-ones at free coins, pins at constants, one-pin at the
     output, trivalent equality chains at fanout): connected, max degree 3, cycle rank E - V + 1 = residual excess;
 W3  a vertex sweep storing partial sums indexed by the crossing wires gives (count)/2^(free coins) equal to the
     brute-force conditional acceptance probability given the revealed values (exact fractions);
 W4  reducing the graph (remove degree <= 2 vertices, loops, parallel pairs) never raises the cycle rank and ends in the
     empty graph or a simple cubic graph with N = 2 * (cycle rank) - 2 vertices.
Also the numbers: c3 = (3/(4 pi)) arccos(5/6), 7.14 c3, and the thresholds."""
import itertools, random
from fractions import Fraction as Fr
from math import acos, pi
random.seed(218)

def rand_circuit(r0, g0):
    nodes = [("coin",) for _ in range(r0)]
    for _ in range(g0): nodes.append(("gate", random.randrange(len(nodes)), random.randrange(len(nodes)), random.randrange(16)))
    return trim(nodes)
def trim(nodes):
    out = len(nodes) - 1; used = set(); stack = [out]
    while stack:
        v = stack.pop()
        if v in used: continue
        used.add(v)
        if nodes[v][0] == "gate": stack += [nodes[v][1], nodes[v][2]]
    order = sorted(used); idx = {v: i for i, v in enumerate(order)}; res = []
    for v in order:
        n = nodes[v]
        res.append(("gate", idx[n[1]], idx[n[2]], n[3]) if n[0] == "gate" else n)
    return res
def tt(code, x, y): return (code >> (2 * x + y)) & 1
def fanouts(circ):
    f = [0] * len(circ)
    for n in circ:
        if n[0] == "gate": f[n[1]] += 1; f[n[2]] += 1
    return f
def excess(circ):
    f = fanouts(circ); return sum(f[i] - 1 for i in range(len(circ) - 1))
def evaluate(circ, coinvals):
    val = []; it = iter(coinvals)
    for n in circ:
        if n[0] == "coin": val.append(next(it))
        elif n[0] == "const": val.append(n[1])
        else: val.append(tt(n[3], val[n[1]], val[n[2]]))
    return val

def network(circ):
    """Tensors: (list of edge ids, dict assignment-tuple -> int)."""
    f = fanouts(circ); tensors = []; ne = 0; ports = {}                     # ports[(v, k)] = edge id of the k-th use of v
    out_edge = {}
    for v, n in enumerate(circ):
        uses = f[v] if v != len(circ) - 1 else 1
        e0 = ne; ne += 1; out_edge[v] = e0; cur = e0; plist = []
        for k in range(uses - 1):                                           # equality chain
            a = ne; b = ne + 1; ne += 2; tensors.append(([cur, a, b], {(0, 0, 0): 1, (1, 1, 1): 1})); plist.append(a); cur = b
        plist.append(cur); ports[v] = plist
    used = {v: 0 for v in range(len(circ))}
    def take(v):
        e = ports[v][used[v]]; used[v] += 1; return e
    for v, n in enumerate(circ):
        if n[0] == "coin": tensors.append(([out_edge[v]], {(0,): 1, (1,): 1}))
        elif n[0] == "const": tensors.append(([out_edge[v]], {(n[1],): 1}))
        else:
            ea = take(n[1]); eb = take(n[2])
            tensors.append(([ea, eb, out_edge[v]], {(x, y, tt(n[3], x, y)): 1 for x in (0, 1) for y in (0, 1)}))
    tensors.append(([take(len(circ) - 1)], {(1,): 1}))
    return tensors, ne
def sweep(tensors):
    remaining = {}
    for edges, _ in tensors:
        for e in edges: remaining[e] = remaining.get(e, 0) + 1
    table = {(): 1}; open_edges = []; maxcut = 0
    for edges, ent in tensors:
        new = {}; new_open = open_edges + [e for e in edges if e not in open_edges]
        for key, val in table.items():
            asg = dict(zip(open_edges, key))
            for tup, w in ent.items():
                if all(asg.get(e, b) == b for e, b in zip(edges, tup)) and len({(e, b) for e, b in zip(edges, tup)}) == len(set(edges)):
                    a2 = dict(asg); a2.update(zip(edges, tup)); k2 = tuple(a2[e] for e in new_open); new[k2] = new.get(k2, 0) + val * w
        for e in edges: remaining[e] -= 1
        keep = [e for e in new_open if remaining[e] > 0]; table = {}
        for key, val in new.items():
            a2 = dict(zip(new_open, key)); k3 = tuple(a2[e] for e in keep); table[k3] = table.get(k3, 0) + val
        open_edges = keep; maxcut = max(maxcut, len(keep))
    return table.get((), 0), maxcut
def reduce_graph(tensors):
    adj = {}; E = []
    ends = {}
    for i, (edges, _) in enumerate(tensors):
        for e in edges: ends.setdefault(e, []).append(i)
    edges = [tuple(v) for v in ends.values()]; assert all(len(x) == 2 for x in edges)
    V = set(range(len(tensors)))
    def rank(V, edges): return len(edges) - len(V) + 1
    c0 = rank(V, edges); changed = True
    while changed and V:
        changed = False
        loops = [e for e in edges if e[0] == e[1]]
        if loops: edges.remove(loops[0]); changed = True; continue
        deg = {v: 0 for v in V}
        for a, b in edges: deg[a] += 1; deg[b] += 1
        low = [v for v in V if deg[v] <= 2]
        if low:
            v = low[0]; inc = [e for e in edges if v in e]
            for e in inc: edges.remove(e)
            if len(inc) == 2:
                x = inc[0][0] if inc[0][1] == v else inc[0][1]; y = inc[1][0] if inc[1][1] == v else inc[1][1]; edges.append((x, y))
            V.discard(v); changed = True; continue
        seen = {}
        for e in edges:
            key = frozenset(e)
            if key in seen:
                a, b = e; edges = [((a if x == b else x), (a if y == b else y)) for x, y in edges if frozenset((x, y)) != key or False]
                # contracting the pair removes both parallel edges and merges b into a
                V.discard(b); changed = True; break
            seen[key] = True
    return c0, V, edges

cases = 0; cores = 0; maxc = 0
for trial in range(700):
    circ = rand_circuit(random.randint(2, 8), random.randint(3, 16)); f = fanouts(circ); splits = [v for v in range(len(circ) - 1) if f[v] >= 2]
    e0 = excess(circ); j = random.randint(0, len(splits)); ncoins = sum(1 for n in circ if n[0] == "coin")
    allvals = [evaluate(circ, bits) for bits in itertools.product((0, 1), repeat=ncoins)]
    pick = random.choice(allvals); revealed = {v: pick[v] for v in splits[:j]}
    cond = [vals for vals in allvals if all(vals[v] == b for v, b in revealed.items())]; target = Fr(sum(vals[-1] for vals in cond), len(cond))
    # residual: each use of a revealed vertex becomes its own constant leaf
    nodes = list(circ); res = []
    for v, n in enumerate(circ):
        if n[0] == "gate":
            ins = []
            for src in (n[1], n[2]):
                if src in revealed: nodes.append(("const", revealed[src])); ins.append(len(nodes) - 1)
                else: ins.append(src)
            nodes[v] = ("gate", ins[0], ins[1], n[3])
    order = [i for i in range(len(nodes)) if nodes[i][0] != "gate"] + [i for i in range(len(nodes)) if nodes[i][0] == "gate"]
    pos = {v: i for i, v in enumerate(order)}; re = [("gate", pos[nodes[v][1]], pos[nodes[v][2]], nodes[v][3]) if nodes[v][0] == "gate" else nodes[v] for v in order]
    # keep the original output last: gates keep their relative order, and the output is the last gate
    resid = trim(re)
    if (len(circ) - 1) in revealed: continue
    eres = excess(resid); assert eres <= e0 - j
    tensors, ne = network(resid); V = len(tensors); assert all(len(ed) <= 3 for ed, _ in tensors) and ne - V + 1 == eres
    free = sum(1 for n in resid if n[0] == "coin"); count, cut = sweep(tensors); assert Fr(count, 2 ** free) == target
    c0, Vc, Ec = reduce_graph(tensors); assert c0 == eres
    if Vc:
        deg = {v: 0 for v in Vc}
        for a_, b_ in Ec: deg[a_] += 1; deg[b_] += 1
        cfin = len(Ec) - len(Vc) + 1
        assert all(d == 3 for d in deg.values()) and len({frozenset(e) for e in Ec}) == len(Ec) and len(Vc) == 2 * cfin - 2 and cfin <= eres; cores += 1; maxc = max(maxc, len(Vc))
    cases += 1
print(f"W1-W4: {cases} (circuit, revealed prefix) cases: residual excess <= excess - revealed; cycle rank of the network = residual excess; the sweep count / 2^(free coins) equals the brute-force conditional probability; {cores} nonempty cores, all simple cubic with N = 2 * (cycle rank) - 2 (largest N = {maxc})")
c3 = 3 / (4 * pi) * acos(5 / 6)
print(f"c3 = (3/(4 pi)) arccos(5/6) = {c3:.6f}; 7.14 c3 = {7.14 * c3:.5f} (<= .99834); n/c3 = {1 / c3:.4f} n, so N <= 7.14n leaves margin {1 - 7.14 * c3:.5f} n in the exponent")
print(f"with pathwidth n/6 + o(n) instead (Fomin-Hoie, from memory): N < 6n, residual excess < 3n, total excess < 5n, gates < 8n")
