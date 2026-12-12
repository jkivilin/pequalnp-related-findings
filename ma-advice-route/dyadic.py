#!/usr/bin/env python3
"""Project 221 (post 20350932): exact small checks of the boundary normalisation and the digit truncation.

N1  Boundary normalisation.  Random circuits -> tensor network with weight 1/2 at each free coin, gate relations,
    directed trivalent equality chains and the output pinned to 1.  The full contraction equals the acceptance
    probability.  For random vertex subsets ("clusters") every entry (sum over the cluster's internal edges for a fixed
    assignment of its boundary edges) is a dyadic rational in [0, 1].
N2  Digit truncation, on random small networks with dyadic entries in [0, 1] whose binary expansions are much LONGER
    than L: replace each entry by its digit polynomial sum_j b_j V^j.
    (a) contracting the polynomials truncated at degree L, modulo V^(L+1), gives exactly the coefficients of degree <= L
        of the contraction with the full (untruncated) digit polynomials;
    (b) every coefficient c_j is <= 2^M C(j + N - 1, N - 1);
    (c) the full contraction at V = 1/2 is the exact value p, and 0 <= p - (truncated contraction at 1/2)
        <= 2^(-L/2) 2^M (1 - 2^(-1/2))^(-N).
N3  The parameter arithmetic."""
import itertools, random
from fractions import Fraction as Fr
from math import comb, log2, sqrt
random.seed(221)

def rand_circuit(r0, g0):
    nodes = [("coin",) for _ in range(r0)]
    for _ in range(g0): nodes.append(("gate", random.randrange(len(nodes)), random.randrange(len(nodes)), random.randrange(16)))
    out = len(nodes) - 1; used = set(); stack = [out]
    while stack:
        v = stack.pop()
        if v in used: continue
        used.add(v)
        if nodes[v][0] == "gate": stack += [nodes[v][1], nodes[v][2]]
    order = sorted(used); idx = {v: i for i, v in enumerate(order)}
    return [("gate", idx[nodes[v][1]], idx[nodes[v][2]], nodes[v][3]) if nodes[v][0] == "gate" else nodes[v] for v in order]
def tt(code, x, y): return (code >> (2 * x + y)) & 1
def network(circ):
    f = [0] * len(circ)
    for n in circ:
        if n[0] == "gate": f[n[1]] += 1; f[n[2]] += 1
    tensors = []; ne = 0; ports = {}; out_edge = {}
    for v in range(len(circ)):
        uses = f[v] if v != len(circ) - 1 else 1; e0 = ne; ne += 1; out_edge[v] = e0; cur = e0; pl = []
        for k in range(uses - 1):
            a, b = ne, ne + 1; ne += 2; tensors.append(([cur, a, b], {(0, 0, 0): Fr(1), (1, 1, 1): Fr(1)})); pl.append(a); cur = b
        pl.append(cur); ports[v] = pl
    used = {v: 0 for v in range(len(circ))}
    def take(v):
        e = ports[v][used[v]]; used[v] += 1; return e
    for v, n in enumerate(circ):
        if n[0] == "coin": tensors.append(([out_edge[v]], {(0,): Fr(1, 2), (1,): Fr(1, 2)}))
        else:
            ea, eb = take(n[1]), take(n[2]); tensors.append(([ea, eb, out_edge[v]], {(x, y, tt(n[3], x, y)): Fr(1) for x in (0, 1) for y in (0, 1)}))
    tensors.append(([take(len(circ) - 1)], {(1,): Fr(1)}))
    return tensors, ne
def brute(circ):
    coins = [i for i, n in enumerate(circ) if n[0] == "coin"]; acc = 0
    for bits in itertools.product((0, 1), repeat=len(coins)):
        val = {}
        for c, b in zip(coins, bits): val[c] = b
        for i, n in enumerate(circ):
            if n[0] == "gate": val[i] = tt(n[3], val[n[1]], val[n[2]])
        acc += val[len(circ) - 1]
    return Fr(acc, 2 ** len(coins))
def contract(tensors, edges_free=()):
    """Sum over all edges not in edges_free; returns dict assignment(edges_free) -> value.  Brute force over edges."""
    all_edges = sorted({e for ed, _ in tensors for e in ed}); internal = [e for e in all_edges if e not in edges_free]; out = {}
    for bfix in itertools.product((0, 1), repeat=len(edges_free)):
        asg = dict(zip(edges_free, bfix)); tot = 0
        for bits in itertools.product((0, 1), repeat=len(internal)):
            asg.update(zip(internal, bits)); prod = 1
            for ed, ent in tensors:
                prod = prod * ent.get(tuple(asg[e] for e in ed), 0)
                if not prod: break
            tot = tot + prod
        out[bfix] = tot
    return out
def is_dyadic(x): d = Fr(x).denominator; return d & (d - 1) == 0

cnt = 0; ent = 0
for trial in range(250):
    circ = rand_circuit(random.randint(2, 5), random.randint(2, 6)); tensors, ne = network(circ)
    if ne > 16: continue
    assert contract(tensors)[()] == brute(circ)
    count = {}
    for ed, _ in tensors:
        for e in ed: count.setdefault(e, 0)
    for _ in range(6):
        S = [t for t in tensors if random.random() < 0.5]
        if not S: continue
        mult = {}
        for ed, _ in S:
            for e in ed: mult[e] = mult.get(e, 0) + 1
        boundary = sorted(e for e, c in mult.items() if c == 1 and sum(1 for ed, _ in tensors if e in ed) == 2)
        vals = contract(S, tuple(boundary))
        for v in vals.values(): assert 0 <= v <= 1 and is_dyadic(v); ent += 1
    cnt += 1
print(f"N1: {cnt} random circuits: the weighted contraction equals the acceptance probability; {ent} cluster entries (random vertex subsets, every boundary assignment) are all dyadic rationals in [0, 1]")

def digits(x, maxlen=200):
    out = []; x = Fr(x)
    for j in range(maxlen):
        b = int(x >= 1) if j == 0 else int(2 * x >= 1)
        if j == 0: x -= b
        else: x = 2 * x - b
        out.append(b)
        if x == 0: break
    return out                                                     # x = sum_j out[j] 2^-j
def pmul(a, b, cap):
    out = [0] * min(len(a) + len(b) - 1, cap + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > cap: break
                out[i + j] += x * y
    return out
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
cases = 0; worst = 0.0
for trial in range(120):
    # a small random network: N vertices of degree <= 3 on M edges, entries random dyadics in [0,1] with up to 24 digits
    Nv = random.randint(2, 5); M = random.randint(Nv - 1, 6); edges_of = [[] for _ in range(Nv)]
    for e in range(M):
        cand = [v for v in range(Nv) if len(edges_of[v]) < 3]
        if len(cand) < 2: break
        a, b = random.sample(cand, 2); edges_of[a].append(e); edges_of[b].append(e)
    Mreal = max([e for ed in edges_of for e in ed], default=-1) + 1
    if Mreal == 0 or any(not ed for ed in edges_of): continue
    tens = []
    for ed in edges_of:
        tens.append((ed, {bits: Fr(random.randint(0, 2 ** 24), 2 ** 24) if random.random() < 0.9 else Fr(1) for bits in itertools.product((0, 1), repeat=len(ed))}))
    p = contract(tens)[()]
    L = random.choice((6, 10, 14)); FULL = 24 * Nv + 2
    def poly_contract(cap, trunc):
        tot = [0]
        for bits in itertools.product((0, 1), repeat=Mreal):
            prod = [1]
            for ed, ent_ in tens:
                d = digits(ent_[tuple(bits[e] for e in ed)])
                if trunc is not None: d = d[:trunc + 1]
                prod = pmul(prod, d, cap)
            tot = padd(tot, prod)
        return tot
    full = poly_contract(FULL, None); tr = poly_contract(L, L)
    assert sum(Fr(c, 2 ** j) for j, c in enumerate(full)) == p
    assert tr == full[:L + 1] + [0] * max(0, L + 1 - len(full)) or tr == full[:len(tr)]
    assert all(c <= 2 ** Mreal * comb(j + Nv - 1, Nv - 1) for j, c in enumerate(full))
    approx = sum(Fr(c, 2 ** j) for j, c in enumerate(tr)); gap = p - approx; bound = 2 ** (-L / 2) * 2 ** Mreal * (1 - 2 ** -0.5) ** (-Nv)
    assert 0 <= gap <= bound; worst = max(worst, float(gap) / bound); cases += 1
print(f"N2: {cases} random networks with 24-digit dyadic entries and L in {{6, 10, 14}}: truncating the entries at L and contracting mod V^(L+1) gives exactly the low coefficients of the full digit-polynomial contraction; c_j <= 2^M C(j+N-1, N-1); the full polynomial at 1/2 is the exact value; 0 <= p - truncated <= 2^(-L/2) 2^M (1 - 2^(-1/2))^(-N) (largest gap/bound {worst:.3f})")
print(f"N3: log2(1/(1 - 2^-0.5)) = {-log2(1 - 2 ** -0.5):.4f}; N <= 5e gives {5 * -log2(1 - 2 ** -0.5):.3f} e <= 10 s; tail exponent -20s + 6s + 10s = -4s; coefficient bound M + L + N <= 6s + 40s + 5s = 51s < 64s; ring parameters P0 = 64s, l = 40s + 1 (<= Cs with C = 64); edges <= 6s; degree 3")
