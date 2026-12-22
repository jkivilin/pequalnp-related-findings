#!/usr/bin/env python3
"""SP448 Target U: circuits for f(t) = [|t & S| <= 1] in the triple-slice model, built and checked.
Self-contained; python3 -I.  Usage: upper.py KMAX_TABLE KMAX_VERIFY_ALL_TRIPLES KMAX_VERIFY_SUBSETS SEED
Circuits are built as monotone circuits for T2(z) (z_v = [v in t], v in S) whose leaves are z_v, z_u OR z_v,
z_u AND z_v, then dualized (AND <-> OR; z_v -> Q_v, (z_u OR z_v) -> V_uv, (z_u AND z_v) -> R_uv), so the model
circuit has the same number of AND/OR gates and computes NOT T2 = f (sp447 NOTES.md, observation 1).
Families:
  sp447   : sp447 grid exactly (rows = consecutive blocks, T2 of m wires by the running chain, 3m - 5 gates)
  gridR   : a x b grid with even-margin layouts; T2 of the row/column wires by the cheaper of the chain and a
            recursive grid on wires (U2 of PLAN.md)
  multi   : complete multipartite graph scheme (Krapivin-Przybocki-Subercaseaux arXiv:2603.28954 Thm 6,
            adapted): elements = edges, y_i = OR of incident elements (free pairs), per part (OR, T2) of the
            y's, T2(z) = OR_parts T2(part) OR T3(part ORs)
Checks: every reported circuit is evaluated with the model semantics (Lean Inp.val) on ALL triples of n = 3k
vertices for k <= KMAX_VERIFY_ALL_TRIPLES, and on all sets X = t & S, |X| <= 3 (bit-parallel) for
k <= KMAX_VERIFY_SUBSETS; the gate count is counted on the built circuit after removing unused gates.
"""
import sys, math, itertools, random
from functools import lru_cache

# ---------------- circuit in z-world
class Z:
    def __init__(s): s.nodes = []
    def leaf(s, *a): s.nodes.append(a); return len(s.nodes) - 1
    def g(s, op, a, b):
        if a is None: return b
        if b is None: return a
        s.nodes.append((op, a, b)); return len(s.nodes) - 1
def prune(nodes, out):
    keep = set(); st = [out]
    while st:
        i = st.pop()
        if i in keep: continue
        keep.add(i)
        if nodes[i][0] in ('and', 'or'): st += [nodes[i][1], nodes[i][2]]
    idx = {}; new = []
    for i, a in enumerate(nodes):
        if i in keep:
            new.append((a[0], idx[a[1]], idx[a[2]]) if a[0] in ('and', 'or') else a); idx[i] = len(new) - 1
    return new, idx[out]
def dualize(nodes):
    m = []
    for a in nodes:
        if a[0] == 'and': m.append(('or', a[1], a[2]))
        elif a[0] == 'or': m.append(('and', a[1], a[2]))
        elif a[0] == 'z': m.append(('Q', a[1]))
        elif a[0] == 'por': m.append(('V', min(a[1:]), max(a[1:])))
        elif a[0] == 'pand': m.append(('R', min(a[1:]), max(a[1:])))
    return m
def gates(nodes): return sum(1 for a in nodes if a[0] in ('and', 'or'))

# ---------------- building blocks (z-world)
def or_pairs(c, vs):
    ws = [c.leaf('por', vs[i], vs[i + 1]) for i in range(0, len(vs) - 1, 2)]
    if len(vs) % 2: ws.append(c.leaf('z', vs[-1]))
    w = ws[0]
    for u in ws[1:]: w = c.g('or', w, u)
    return w
def or_chain(c, ws):
    w = ws[0]
    for u in ws[1:]: w = c.g('or', w, u)
    return w

@lru_cache(None)
def s2cost(m, need_or):
    """(cost, plan) for T2 (and OR if need_or) of m wires; plan = ('chain',) or ('grid', a)"""
    if m == 1: return (0, ('chain',))
    best = (3 * m - 5 + (1 if need_or else 0), ('chain',))
    for a in range(2, m):
        b = -(-m // a)
        if b < 2 or b > m: continue
        rows = [m // a + (1 if i < m % a else 0) for i in range(a)]
        if min(rows) < 1: continue
        cost = (m - a) + (m - b) + s2cost(a, need_or)[0] + s2cost(b, False)[0] + 1
        if cost < best[0]: best = (cost, ('grid', a))
    return best
def s2(c, ws, need_or, chain_only=False):
    """returns (t2 wire or None, or wire or None)"""
    m = len(ws)
    if m == 1: return (None, ws[0])
    plan = ('chain',) if chain_only else s2cost(m, need_or)[1]
    if plan[0] == 'chain':
        t = c.g('and', ws[0], ws[1])
        o = c.g('or', ws[0], ws[1]) if (m > 2 or need_or) else None
        for i in range(2, m):
            t = c.g('or', t, c.g('and', o, ws[i]))
            if i < m - 1 or need_or: o = c.g('or', o, ws[i])
        return (t, o if need_or else None)
    a = plan[1]
    rows, pos = [], 0
    for i in range(a):
        sz = m // a + (1 if i < m % a else 0); rows.append(ws[pos:pos + sz]); pos += sz
    b = max(len(r) for r in rows)
    cols = [[r[j] for r in rows if j < len(r)] for j in range(b)]
    tr, orr = s2(c, [or_chain(c, r) for r in rows], need_or)
    tc, _ = s2(c, [or_chain(c, q) for q in cols], False)
    return (c.g('or', tr, tc), orr)
def t3_chain(c, ws):
    """T3 of wires by the running (OR, T2, T3) chain; None if fewer than 3"""
    m = len(ws)
    if m < 3: return None
    o, t2, t3 = ws[0], None, None
    for i in range(1, m):
        r = ws[i]; last = (i == m - 1)
        if t2 is not None: t3 = c.g('or', t3, c.g('and', t2, r)) if t3 is not None else c.g('and', t2, r)
        if not last:
            t2 = c.g('or', t2, c.g('and', o, r)) if t2 is not None else c.g('and', o, r)
            if i < m - 2: o = c.g('or', o, r)
    return t3

# ---------------- families
def fam_sp447(k, a):
    c = Z()
    rows = [list(range(i * k // a, (i + 1) * k // a)) for i in range(a)]
    b = max(len(r) for r in rows)
    cols = [[r[j] for r in rows if j < len(r)] for j in range(b)]
    tr, _ = s2(c, [or_pairs(c, r) for r in rows], False, chain_only=True)
    tc, _ = s2(c, [or_pairs(c, q) for q in cols], False, chain_only=True)
    return c, c.g('or', tr, tc)

def even_margins(k, a):
    """row sums for k cells in a rows, as equal as possible, even where possible; None if impossible"""
    if k < a: return None
    base = [k // a + (1 if i < k % a else 0) for i in range(a)]
    # make sums even by moving 1 between odd rows (pairs of odd rows)
    odd = [i for i in range(a) if base[i] % 2]
    for j in range(0, len(odd) - 1, 2):
        base[odd[j]] += 1; base[odd[j + 1]] -= 1
    return base
def gale_ryser(rs, cs):
    """0/1 matrix with row sums rs, column sums cs (greedy); None if it fails"""
    rem = list(cs); cells = []
    for i in sorted(range(len(rs)), key=lambda i: -rs[i]):
        order = sorted(range(len(cs)), key=lambda j: -rem[j])
        if rs[i] > len(cs) or any(rem[j] <= 0 for j in order[:rs[i]]): return None
        for j in order[:rs[i]]: rem[j] -= 1; cells.append((i, j))
    return cells if all(r == 0 for r in rem) else None
def fam_gridR(k, a, b, chain_only=False):
    rs = even_margins(k, a); cs = even_margins(k, b)
    if rs is None or cs is None or min(rs) < 1 or min(cs) < 1: return None
    cells = gale_ryser(rs, cs)
    if cells is None: return None
    c = Z()
    rows = [[] for _ in range(a)]; cols = [[] for _ in range(b)]
    for v, (i, j) in enumerate(sorted(cells)): rows[i].append(v); cols[j].append(v)
    tr, _ = s2(c, [or_pairs(c, r) for r in rows], False, chain_only)
    tc, _ = s2(c, [or_pairs(c, q) for q in cols], False, chain_only)
    return c, c.g('or', tr, tc)

def t3cost(m): return 0 if m < 3 else 2 if m == 3 else 5 * m - 13
def multi_formula(sizes, degs):
    """gate count of build_multi from the degrees (vertex -> degree); asserted against the built circuit"""
    vc = sum(-(-d // 2) - 1 for d in degs.values() if d > 0)
    used = [sum(1 for i in range(q) if degs.get((p, i), 0) > 0) for p, q in enumerate(sizes)]
    used = [u for u in used if u > 0]
    pc = sum(s2cost(u, len(used) >= 3)[0] for u in used)
    nw = sum(1 for u in used if u >= 2)
    return vc + pc + t3cost(len(used)) + nw + (1 if len(used) >= 3 else 0) - 1
def choose_edges(rng, sizes, k, iters, restarts=3):
    """k edges of the complete multipartite graph with part sizes `sizes`; hill-climb on multi_formula"""
    verts = [(p, i) for p, q in enumerate(sizes) for i in range(q)]
    E = [(u, v) for u, v in itertools.combinations(verts, 2) if u[0] != v[0]]
    if len(E) < k: return None
    best = None
    for restart in range(restarts):
        sel = set(rng.sample(range(len(E)), k))
        degs = {}
        for i in sel:
            for x in E[i]: degs[x] = degs.get(x, 0) + 1
        cur = multi_formula(sizes, degs)
        for _ in range(iters):
            a = rng.choice(tuple(sel)); b = rng.randrange(len(E))
            if b in sel: continue
            for x in E[a]: degs[x] -= 1
            for x in E[b]: degs[x] = degs.get(x, 0) + 1
            c2 = multi_formula(sizes, degs)
            if c2 <= cur: sel = (sel - {a}) | {b}; cur = c2
            else:
                for x in E[b]: degs[x] -= 1
                for x in E[a]: degs[x] += 1
        if best is None or cur < best[0]: best = (cur, [E[i] for i in sorted(sel)])
    return best
def build_multi(sizes, edges):
    c = Z()
    inc = {}
    for x, (u, v) in enumerate(edges): inc.setdefault(u, []).append(x); inc.setdefault(v, []).append(x)
    ws, os = [], []
    nparts = sum(1 for p in range(len(sizes)) if any((p, i) in inc for i in range(sizes[p])))
    for p in range(len(sizes)):
        ys = [or_pairs(c, inc[(p, i)]) for i in range(sizes[p]) if (p, i) in inc]
        if not ys: continue
        t, o = s2(c, ys, nparts >= 3); ws.append(t); os.append(o)
    out = t3_chain(c, os)
    for t in ws: out = c.g('or', out, t)
    return c, out
def fam_multi(rng, k, iters, pmax=8, restarts=3):
    """p >= 3 parts: p - 1 parts of size q and one of size last <= q, q in {q0, q0 + 1}"""
    best = None
    for p in range(3, pmax + 1):
        q0 = 1
        while math.comb(p, 2) * q0 * q0 < k: q0 += 1
        for q in (q0, q0 + 1):
            for last in range(1, q + 1):
                sizes = [q] * (p - 1) + [last]
                if sum(x * y for x, y in itertools.combinations(sizes, 2)) < k: continue
                r = choose_edges(rng, sizes, k, iters, restarts)
                if r and (best is None or r[0] < best[0]): best = (r[0], sizes, r[1])
    if best is None: return None
    c, out = build_multi(best[1], best[2])
    n2, _ = prune(c.nodes, out)
    assert gates(n2) == best[0], (k, gates(n2), best[0])
    return c, out, best[1]

# ---------------- verification
def thr(t, p): return len(p) >= t
def inp_val(a, p):
    k = a[0]
    if k == 'Q': return thr(3, p - {a[1]})
    if k == 'R': return thr(2, p - {a[1], a[2]})
    if k == 'V': return thr(3, p - {a[1], a[2]})
    raise ValueError(a)
def check_all_triples(k, model, out):
    n = 3 * k; S = set(range(k))
    for t in itertools.combinations(range(n), 3):
        p = set(t); val = []
        for a in model:
            if a[0] == 'and': val.append(val[a[1]] and val[a[2]])
            elif a[0] == 'or': val.append(val[a[1]] or val[a[2]])
            else: val.append(inp_val(a, p))
        if val[out] != (len(p & S) <= 1): return False
    return True
def check_subsets(k, model, out):
    """all X = t & S with |X| <= 3 (every such X occurs for n >= k + 3; inputs mention only S)"""
    Xs = [X for r in range(4) for X in itertools.combinations(range(k), r)]
    full = (1 << len(Xs)) - 1
    inm = [0] * k
    for b, X in enumerate(Xs):
        for v in X: inm[v] |= 1 << b
    target = 0
    for b, X in enumerate(Xs):
        if len(X) <= 1: target |= 1 << b
    val = []
    for a in model:
        if a[0] == 'and': val.append(val[a[1]] & val[a[2]])
        elif a[0] == 'or': val.append(val[a[1]] | val[a[2]])
        elif a[0] == 'Q': val.append(full & ~inm[a[1]])
        elif a[0] == 'V': val.append(full & ~(inm[a[1]] | inm[a[2]]))
        elif a[0] == 'R': val.append(full & ~(inm[a[1]] & inm[a[2]]))
    return val[out] == target

def check_w2(k, model, out):
    """z-world correctness on all points of weight 1 and 2; with monotonicity this is correctness on all
    triples (the model value on t is NOT Psi(z(t)) by De Morgan; Psi monotone, so Psi = T2 everywhere).
    Bit-parallel over the k + C(k,2) points; values are freed after their last use."""
    npts = k + k * (k - 1) // 2
    nbytes = (npts + 7) // 8
    ba = [bytearray(nbytes) for _ in range(k)]
    for v in range(k): ba[v][v >> 3] |= 1 << (v & 7)
    b = k
    for u in range(k):
        for v in range(u + 1, k):
            ba[u][b >> 3] |= 1 << (b & 7); ba[v][b >> 3] |= 1 << (b & 7); b += 1
    inm = [int.from_bytes(x, 'little') for x in ba]; del ba
    full = (1 << npts) - 1
    target = (1 << k) - 1                      # f = 1 exactly on the k weight-1 points
    last = {}
    for i, a in enumerate(model):
        if a[0] in ('and', 'or'): last[a[1]] = i; last[a[2]] = i
    val = [None] * len(model)
    for i, a in enumerate(model):
        if a[0] == 'and': val[i] = val[a[1]] & val[a[2]]
        elif a[0] == 'or': val[i] = val[a[1]] | val[a[2]]
        elif a[0] == 'Q': val[i] = full & ~inm[a[1]]
        elif a[0] == 'V': val[i] = full & ~(inm[a[1]] | inm[a[2]])
        elif a[0] == 'R': val[i] = full & ~(inm[a[1]] & inm[a[2]])
        if a[0] in ('and', 'or'):
            for j in (a[1], a[2]):
                if last.get(j) == i: val[j] = None
    return val[out] == target
def finish(c, out):
    nodes, o = prune(c.nodes, out)
    model = dualize(nodes)
    # distinct inputs: no repeated pair leaves required, but pairs must be proper
    assert all(a[1] != a[2] for a in model if a[0] in ('V', 'R'))
    return model, o, gates(model)

if __name__ == "__main__":
    kmax, kall, ksub, seed = map(int, sys.argv[1:5])
    rng = random.Random(seed)
    print("k | sp447(a) | formula k+(o_r+o_c)/2+2(a+b)-9 | gridChain | gridR | multi(sizes) | best | checks")
    fails = 0
    for k in range(4, kmax + 1):
        res = {}
        # sp447 and its formula
        best447 = None
        for a in range(2, k // 2 + 1):
            c, out = fam_sp447(k, a); m, o, gc = finish(c, out)
            rows = [list(range(i * k // a, (i + 1) * k // a)) for i in range(a)]
            b = max(len(r) for r in rows)
            cols = [[r[j] for r in rows if j < len(r)] for j in range(b)]
            orr = sum(len(r) % 2 for r in rows); occ = sum(len(q) % 2 for q in cols)
            formula = k + (orr + occ) // 2 + 2 * (a + b) - 9 if (orr + occ) % 2 == 0 else None
            assert formula == gc, (k, a, gc, formula)
            if best447 is None or gc < best447[0]: best447 = (gc, a, m, o)
        res['sp447'] = best447
        bc = bR = None
        for a in range(2, k // 2 + 1):
            for b in range(a, k // 2 + 1):
                if a * b < k: continue
                for chain_only in (True, False):
                    r = fam_gridR(k, a, b, chain_only)
                    if r is None: continue
                    m, o, gc = finish(*r)
                    if chain_only and (bc is None or gc < bc[0]): bc = (gc, (a, b), m, o)
                    if not chain_only and (bR is None or gc < bR[0]): bR = (gc, (a, b), m, o)
        res['gridChain'], res['gridR'] = bc, bR
        mu = fam_multi(rng, k, 150 if k <= 40 else 60)
        if mu:
            m, o, gc = finish(mu[0], mu[1]); res['multi'] = (gc, tuple(mu[2]), m, o)
        best = min((v for v in res.values() if v), key=lambda v: v[0])
        checks = []
        for name, v in res.items():
            if not v: continue
            if k <= ksub:
                ok = check_subsets(k, v[2], v[3]); checks.append(f"{name}:{'ok' if ok else 'FAIL'}"); fails += not ok
            if k <= kall:
                ok = check_all_triples(k, v[2], v[3]); checks.append(f"{name}-alltriples:{'ok' if ok else 'FAIL'}"); fails += not ok
        fmt = lambda v: f"{v[0]}@{v[1]}" if v else "-"
        print(f"{k} | {fmt(res['sp447'])} | = | {fmt(res['gridChain'])} | {fmt(res['gridR'])} | {fmt(res.get('multi'))} | "
              f"{best[0]} | {' '.join(checks)}", flush=True)
    print(f"FAILURES: {fails}", flush=True)
    # asymptotic list: cheaper search, weight-<=2 check
    print("ASYMPTOTIC k | gridR best (a,b) | multi best (sizes) | k+sqrt(2k) | k+2sqrt(k) | check_w2")
    for k in [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else []:
        bR = None
        s = math.isqrt(k)
        for a in range(max(2, s - 6), s + 7):
            for b in range(a, s + 12):
                if a * b < k or a * b > k + 4 * s: continue
                r = fam_gridR(k, a, b)
                if r is None: continue
                m, o, gc = finish(*r)
                if bR is None or gc < bR[0]: bR = (gc, (a, b), m, o)
        mu = fam_multi(rng, k, 400, pmax=10, restarts=2)
        m, o, gc = finish(mu[0], mu[1])
        ver = k <= 1000
        ok1 = check_w2(k, bR[2], bR[3]) if (bR and ver) else 'not run'; ok2 = check_w2(k, m, o) if ver else 'not run'
        fails += (ok1 is False) + (ok2 is False)
        print(f"ASYMPTOTIC {k} | {bR[0]}@{bR[1]} | {gc}@{tuple(mu[2])} | {k + math.sqrt(2 * k):.1f} | {k + 2 * math.sqrt(k):.1f} | "
              f"gridR:{ok1} multi:{ok2}", flush=True)
    print(f"FAILURES (all): {fails}")
