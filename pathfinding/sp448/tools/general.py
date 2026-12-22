#!/usr/bin/env python3
"""SP448: checks for the general-class lower bound (PROOF.md Section 3).  Self-contained; python3 -I.
Usage: general.py SP424_CERT_DIR SEED NRANDOM
Part A (Lemma D, pure combinatorics): random AND/OR DAGs whose leaves are constants 0/1 or variables, all
  gates used; propagate constants syntactically; if the output is not constant, check
  #dead gates >= kappa (= operand slots filled by constant leaves).
Part B (pipeline): correct circuits of the model (sp424 certificates, grid, and the same with x_v-peeling
  and constant junk added) are checked on all triples (n = 3k + 2), then:
  W = {v in S : x_v read}, U = S - W, U-test triples; constant leaves -> propagate -> Phi' (pruned);
  checks: dead >= kappa; every leaf of Phi' is y_u, y_u OR y_v, or y_u AND y_v on the U-test points
  (u, v in U); weight 2 at every u in U; I' >= |U|; Lemma K (c = c' + rho) on Phi'; sum c <= 2I' + |U| R';
  g' = I' + R' - 1; g' >= |U| + log2|U| - 3; |D| >= k + |W|; g >= k + |W| - 1; g >= k + log2(k-|W|) - 3.
"""
import sys, os, json, math, itertools, random

def thr(t, p): return len(p) >= t
def inp_val(a, p):
    k = a[0]
    if k == 'x': return a[1] in p
    if k == 'P': return thr(2, p - {a[1]})
    if k == 'Q': return thr(3, p - {a[1]})
    if k == 'T': return thr(3, p)
    if k == 'U': return thr(1, p - {a[1], a[2]})
    if k == 'R': return thr(2, p - {a[1], a[2]})
    if k == 'V': return thr(3, p - {a[1], a[2]})
    raise ValueError(a)
def isgate(a): return a[0] in ('and', 'or')
def evaluate(nodes, p):
    val = []
    for a in nodes:
        if a[0] == 'and': val.append(val[a[1]] and val[a[2]])
        elif a[0] == 'or': val.append(val[a[1]] or val[a[2]])
        else: val.append(inp_val(a, p))
    return val
def prune(nodes, out):
    keep = set(); st = [out]
    while st:
        i = st.pop()
        if i in keep: continue
        keep.add(i)
        if isgate(nodes[i]): st += [nodes[i][1], nodes[i][2]]
    idx = {}; new = []
    for i, a in enumerate(nodes):
        if i not in keep: continue
        new.append((a[0], idx[a[1]], idx[a[2]]) if isgate(a) else a)
        idx[i] = len(new) - 1
    return new, idx[out]
def fanout(nodes):
    fo = [0] * len(nodes)
    for a in nodes:
        if isgate(a): fo[a[1]] += 1; fo[a[2]] += 1
    return fo

def propagate(nodes, out, const):
    """const: dict leaf index -> 0/1. Returns (rep, dead): rep[i] = ('c',b) or ('n',j) (j = surviving node),
    dead = set of gates removed by propagation."""
    rep = {}; dead = set()
    for i, a in enumerate(nodes):
        if not isgate(a):
            rep[i] = ('c', const[i]) if i in const else ('n', i); continue
        ra, rb = rep[a[1]], rep[a[2]]
        if ra[0] == 'n' and rb[0] == 'n': rep[i] = ('n', i); continue
        dead.add(i)
        if ra[0] == 'c' and rb[0] == 'c':
            rep[i] = ('c', (ra[1] and rb[1]) if a[0] == 'and' else (ra[1] or rb[1]))
        else:
            c, o = (ra, rb) if ra[0] == 'c' else (rb, ra)
            if a[0] == 'and': rep[i] = o if c[1] else ('c', 0)
            else: rep[i] = ('c', 1) if c[1] else o
    return rep, dead

def rebuild(nodes, out, rep):
    """the simplified DAG Phi' (pruned); returns (nodes', out', origin map new->old)"""
    assert rep[out][0] == 'n'
    new = []; idx = {}
    def get(i):
        j = rep[i][1]
        return idx[j]
    for i, a in enumerate(nodes):
        if rep[i] != ('n', i): continue
        if isgate(a): new.append((a[0], get(a[1]), get(a[2])))
        else: new.append(a)
        idx[i] = len(new) - 1
    no = idx[rep[out][1]]
    return prune(new, no)

# ---------- Part A
def partA(rng, trials):
    worst = None; tested = 0
    for _ in range(trials):
        nl = rng.randint(1, 5); ng = rng.randint(1, 10)
        nodes = []
        for _ in range(nl):
            r = rng.random()
            nodes.append(('c0',) if r < 0.2 else ('c1',) if r < 0.4 else ('v', rng.randint(0, 3)))
        for _ in range(ng):
            m = len(nodes); nodes.append((rng.choice(('and', 'or')), rng.randrange(m), rng.randrange(m)))
        nodes, out = prune(nodes, len(nodes) - 1)
        if not isgate(nodes[out]): continue
        const = {i: (1 if a[0] == 'c1' else 0) for i, a in enumerate(nodes) if a[0] in ('c0', 'c1')}
        rep, dead = propagate(nodes, out, const)
        if rep[out][0] == 'c': continue
        fo = fanout(nodes); kappa = sum(fo[i] for i in const)
        tested += 1
        if len(dead) < kappa: return False, tested, (nodes, out)
    return True, tested, None

# ---------- circuits
def from_cert(path):
    d = json.load(open(path)); nodes = []; name = {}
    def leaf(s):
        if s in name: return name[s]
        u, v = s[1:].split('_'); nodes.append((s[0], int(u), int(v))); name[s] = len(nodes) - 1; return name[s]
    gi = []
    for (l, r, op) in d['circuit']:
        li = gi[int(l[1:])] if l[0] == 'g' else leaf(l)
        ri = gi[int(r[1:])] if r[0] == 'g' else leaf(r)
        nodes.append((op, li, ri)); gi.append(len(nodes) - 1)
    return d['k'], nodes, gi[-1]
class B:
    def __init__(s): s.nodes = []
    def leaf(s, *a): s.nodes.append(a); return len(s.nodes) - 1
    def gate(s, op, i, j): s.nodes.append((op, i, j)); return len(s.nodes) - 1
    def graft(s, nodes):
        """append a circuit, return the index of its last node"""
        base = len(s.nodes)
        for a in nodes: s.nodes.append((a[0], a[1] + base, a[2] + base) if isgate(a) else a)
        return len(s.nodes) - 1
def grid_nodes(k, a):
    b = B()
    def nor_all(vs):
        ws = [b.leaf('V', vs[i], vs[i + 1]) for i in range(0, len(vs) - 1, 2)]
        if len(vs) % 2: ws.append(b.leaf('Q', vs[-1]))
        w = ws[0]
        for u in ws[1:]: w = b.gate('and', w, u)
        return w
    def not_t2(ws):
        if len(ws) < 2: return None
        nt = b.gate('or', ws[0], ws[1])
        if len(ws) == 2: return nt
        no = b.gate('and', ws[0], ws[1])
        for i in range(2, len(ws)):
            nt = b.gate('and', nt, b.gate('or', no, ws[i]))
            if i < len(ws) - 1: no = b.gate('and', no, ws[i])
        return nt
    rows = [list(range(i * k // a, (i + 1) * k // a)) for i in range(a)]
    bb = max(len(r) for r in rows)
    cols = [[r[j] for r in rows if j < len(r)] for j in range(bb)]
    nr = not_t2([nor_all(r) for r in rows]); nc = not_t2([nor_all(q) for q in cols])
    out = nr if nc is None else nc if nr is None else b.gate('and', nr, nc)
    return prune(b.nodes, out)

def peel(base_k, base_nodes, base_out, extra, form):
    """circuit for S = {0..base_k+extra-1}: vertices base_k.. are peeled with x_v:
       form 0: OR(AND(Q_v, C'), AND(x_v, NOR(S'))) ; form 1: AND(OR(x_v, C'), OR(Q_v, NOR(S')))"""
    nodes, out, k = base_nodes, base_out, base_k
    for e in range(extra):
        v = k; b = B()
        cprime = b.graft(nodes)
        vs = list(range(k))
        ws = [b.leaf('V', vs[i], vs[i + 1]) for i in range(0, len(vs) - 1, 2)]
        if len(vs) % 2: ws.append(b.leaf('Q', vs[-1]))
        nor = ws[0]
        for u in ws[1:]: nor = b.gate('and', nor, u)
        q, x = b.leaf('Q', v), b.leaf('x', v)
        f = form[e % len(form)]
        if f == 0: o = b.gate('or', b.gate('and', q, cprime), b.gate('and', x, nor))
        else: o = b.gate('and', b.gate('or', x, cprime), b.gate('or', q, nor))
        nodes, out = prune(b.nodes, o); k += 1
    return k, nodes, out

def add_junk(rng, k, nodes, out, n, count):
    """replace a random operand c of a random gate by a junk wrapper equal to c on EVERY triple:
       AND(c, P_j | T | U_jl), OR(c, AND(x_l, Q_l)), OR(c, AND(x_l, V_lm)), AND(c, OR(Q_l, x_l)), AND(c, OR(R_vl, x_l))
       (l, m outside S; no input mentions the test vertices k, k+1)"""
    free = [v for v in range(n) if v not in (k, k + 1)]
    outs = [v for v in range(k + 2, n)]
    for _ in range(count):
        gates = [i for i, a in enumerate(nodes) if isgate(a)]
        gi = rng.choice(gates); side = rng.choice((1, 2))
        new = []; idx = {}
        for i, a in enumerate(nodes):
            if i == gi:
                c = idx[a[side]]
                def L(*x): new.append(x); return len(new) - 1
                def G(op, p, q): new.append((op, p, q)); return len(new) - 1
                r = rng.randrange(5); l = rng.choice(outs)
                if r == 0:
                    one = rng.choice([('P', rng.choice(free)), ('T',), ('U',) + tuple(sorted(rng.sample(free, 2)))])
                    j = G('and', c, L(*one))
                elif r == 1: j = G('or', c, G('and', L('x', l), L('Q', l)))
                elif r == 2:
                    m = rng.choice([v for v in outs if v != l]); j = G('or', c, G('and', L('x', l), L('V', min(l, m), max(l, m))))
                elif r == 3: j = G('and', c, G('or', L('Q', l), L('x', l)))
                else: j = G('and', c, G('or', L('R', rng.randrange(k), l), L('x', l)))
                ops = [None, idx[a[1]], idx[a[2]]]; ops[side] = j
                new.append((a[0], ops[1], ops[2]))
            elif isgate(a): new.append((a[0], idx[a[1]], idx[a[2]]))
            else: new.append(a)
            idx[i] = len(new) - 1
        nodes, out = new, idx[out]
    return prune(nodes, out)

# ---------- Part B
def leafform(vals, U, pts):
    """classify a value vector on the U-test points"""
    if all(vals): return ('one',)
    if not any(vals): return ('zero',)
    for u in U:
        if all(vals[i] == (u not in X) for i, X in enumerate(pts)): return ('y', u)
    for u, v in itertools.combinations(U, 2):
        if all(vals[i] == (not (u in X and v in X)) for i, X in enumerate(pts)): return ('or', u, v)
        if all(vals[i] == (u not in X and v not in X) for i, X in enumerate(pts)): return ('and', u, v)
    return ('other',)

def check_circuit(label, k, nodes, out, n):
    nodes, out = prune(nodes, out)
    S = set(range(k)); w, w2 = k, k + 1
    for t in itertools.combinations(range(n), 3):
        p = set(t)
        assert evaluate(nodes, p)[out] == (len(p & S) <= 1), (label, t)
    ment = set()
    for a in nodes:
        if not isgate(a) and a[0] != 'T': ment |= set(a[1:])
    assert w not in ment and w2 not in ment
    g = sum(1 for a in nodes if isgate(a)); fo = fanout(nodes)
    D = [i for i, a in enumerate(nodes) if not isgate(a)]
    W = sorted({a[1] for a in nodes if a[0] == 'x' and a[1] in S}); U = sorted(S - set(W)); kU = len(U)
    pts = [frozenset([x]) for x in U] + [frozenset(p) for p in itertools.combinations(U, 2)]
    trip = [set(X) | ({w, w2} if len(X) == 1 else {w}) for X in pts]
    vals = [evaluate(nodes, p) for p in trip]
    const = {}
    for i in D:
        f = leafform([v[i] for v in vals], U, pts)
        if f[0] in ('one', 'zero'): const[i] = 1 if f[0] == 'one' else 0
    kappa = sum(fo[i] for i in const)
    rep, dead = propagate(nodes, out, const)
    P, po = rebuild(nodes, out, rep)
    gp = sum(1 for a in P if isgate(a)); fop = fanout(P)
    Pv = [evaluate(P, p) for p in trip]
    assert all(Pv[i][po] == vals[i][out] for i in range(len(trip)))
    leaves = [i for i, a in enumerate(P) if not isgate(a)]
    forms = {i: leafform([v[i] for v in Pv], U, pts) for i in leaves}
    formsok = all(f[0] in ('y', 'or', 'and') for f in forms.values())
    wt = {u: 0.0 for u in U}
    for i in leaves:
        f = forms[i]
        for u in f[1:]: wt[u] += 2 / (len(f) - 1)
    weightok = all(wt[u] >= 2 - 1e-9 for u in U)
    Ip = sum(fop[i] for i in leaves); Rp = sum(fop[i] - 1 for i, a in enumerate(P) if isgate(a) and i != po)
    gates = [i for i, a in enumerate(P) if isgate(a)]
    c = {}
    for j, x in enumerate(U):
        v = Pv[j]
        cp = sum(1 for i in gates if P[i][0] == 'or' and v[P[i][1]] != v[P[i][2]])
        rho = sum(1 for i in leaves if forms[i][0] == 'or' and x in forms[i][1:])
        c[x] = cp + rho
    K1 = sum(2.0 ** -c[x] for x in U)
    sumc = sum(c.values())
    # Theorem A route without propagation (Lean kraft_live / cx_le / sum_fanout_le form): splitters at x in U are
    # the R_jl (j, l in S) containing x and the OR gates with both operands live on U whose operands differ at t_x
    ux = {x: vals[j] for j, x in enumerate(U)}
    live = [any(ux[x][i] for x in U) for i in range(len(nodes))]
    gl = [i for i, a in enumerate(nodes) if isgate(a)]
    I = sum(fo[i] for i in D); R = sum(fo[i] - 1 for i in gl if i != out)
    cl, cxle = {}, True
    for x in U:
        v = ux[x]
        sp = sum(1 for i in D if nodes[i][0] == 'R' and x in nodes[i][1:] and set(nodes[i][1:]) <= S) + \
             sum(1 for i in gl if nodes[i][0] == 'or' and live[nodes[i][1]] and live[nodes[i][2]] and v[nodes[i][1]] != v[nodes[i][2]])
        cl[x] = sp
        Dx = sum(1 for i in D if not isgate(nodes[i]) and nodes[i][0] != 'T' and x in nodes[i][1:])
        rhs = Dx + sum(fo[q] - 1 for q in range(len(nodes)) if live[q] and not v[q] and q != out)
        cxle &= sp <= rhs
    KL = sum(2.0 ** -cl[x] for x in U)
    w = len(W)
    thmA = g >= (k + w) * (1 - 2 / (k - w)) + math.log2(k - w) - 1 - 1e-9 if k - w >= 3 else True
    r = dict(KL=KL <= 1 + 1e-12, cxle=cxle, ineqL=sum(cl.values()) <= 2 * I + kU * R, slotC=g == I + R - 1, thmA=thmA,
             dead=len(dead) >= kappa, gsplit=g >= gp + kappa, forms=formsok, weight=weightok, Ik=Ip >= kU,
             K1=K1 <= 1 + 1e-12, ineq=sumc <= 2 * Ip + kU * Rp, slot=gp == Ip + Rp - 1,
             gUb=gp >= kU + math.log2(kU) - 3 - 1e-9, D=len(D) >= k + len(W), gW=g >= k + len(W) - 1,
             gL=g >= k + math.log2(kU) - 3 - 1e-9)
    print(f"{label:22s} k={k:2d} g={g:3d} |W|={len(W)} kappa={kappa:2d} dead={len(dead):2d} g'={gp:3d} I'={Ip:3d} R'={Rp:3d} "
          f"K1={K1:.4f} |D|={len(D):3d} k+log2(k-|W|)-3={k + math.log2(kU) - 3:.3f} "
          + " ".join(f"{a}:{'ok' if b else 'FAIL'}" for a, b in r.items()), flush=True)
    return r

if __name__ == "__main__":
    certdir, seed, nrand = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    ok, tested, bad = partA(rng, nrand)
    print(f"PART A Lemma D (#dead >= kappa) on {tested} random DAGs with non-constant output: {'holds' if ok else 'FAILS ' + repr(bad)}", flush=True)
    res = []
    bases = []
    for f in sorted(os.listdir(certdir)):
        if f.endswith('.json') and json.load(open(os.path.join(certdir, f))).get('result') == 'SAT':
            bases.append((f[:-5],) + from_cert(os.path.join(certdir, f)))
    for k in (8, 12, 16):
        bases.append((f"grid{k}", k) + grid_nodes(k, 4 if k >= 12 else 2))
    for lab, k, nodes, out in bases:
        res.append(check_circuit(lab, k, nodes, out, 3 * k + 2))
        for extra in (1, 2, 3):
            for form in ((0,), (1,), (0, 1)):
                k2, n2, o2 = peel(k, nodes, out, extra, form)
                if k2 > 12: continue
                res.append(check_circuit(f"{lab}+peel{extra}f{''.join(map(str, form))}", k2, n2, o2, 3 * k2 + 2))
        for j in range(3):
            n = 3 * k + 2
            n2, o2 = add_junk(rng, k, nodes, out, n, 1 + j * 2)
            res.append(check_circuit(f"{lab}+junk{1 + 2 * j}", k, n2, o2, n))
            k3, n3, o3 = peel(k, nodes, out, 1, (j % 2,))
            if k3 <= 12:
                n4, o4 = add_junk(rng, k3, n3, o3, 3 * k3 + 2, 2 + j)
                res.append(check_circuit(f"{lab}+peel1+junk{2 + j}", k3, n4, o4, 3 * k3 + 2))
    for key in res[0]:
        print(f"SUMMARY {key}: holds in {sum(1 for r in res if r[key])}/{len(res)} circuits")
