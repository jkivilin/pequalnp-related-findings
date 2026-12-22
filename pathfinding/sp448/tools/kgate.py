#!/usr/bin/env python3
"""SP448 gate G1: check Lemma K and the slot inequality (3) of PLAN.md on concrete circuits.
Self-contained; run with python3 -I.  Usage: kgate.py SP424_CERT_DIR KMAX_GRID
Model (sp431 PROOF.md Section 0, Lean Inp.val): inputs on a triple t (as a set of 3 vertices):
  x_j=[j in t] P_j=thr2(t-{j}) Q_j=thr3(t-{j}) T=thr3(t) U_jl=thr1(t-{j,l}) R_jl=thr2(t-{j,l}) V_jl=thr3(t-{j,l}).
Test triples (sp431 Section 6): t_x = {x, w, w'}, t_xz = {x, z, w}; S = {0..k-1}, w = k, w' = k+1, n = 3k.
For each circuit: all gates used is enforced (unused gates are dropped); the script prints, per circuit,
  K1     : sum_x 2^-c_x <= 1 with c_x = c'_x + rho_x  (c'_x = OR gates whose operands differ at t_x,
           rho_x = R_uv inputs (u,v in S) containing x; this is Lemma K on the pair-expanded DAG)
  K1lit  : sum_x 2^-c'_x  (pair-OR leaves NOT counted; the plan's literal reading)
  K2     : c'_x == sum_{h in Z_x} fo(h) - |Z_x & gates| - sigma_x for every x (exact identity)
  ineq3lit: sum_x c'_x <= sum_x sum_{leaves h in Z_x} fo(h) + sum_gates (fo-1)|Z(h)|
  ineq3  : sum_x c_x  <= 2 I + k R,   g == I + R - 1,   I >= k,   g >= I(1-2/k) + log2 k - 1
  walk   : every pair x != z is separated by an OR gate or an R leaf (x in A, z in B or reverse)
"""
import sys, os, json, math, itertools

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

def evaluate(nodes, p):
    val = []
    for a in nodes:
        if a[0] == 'and': val.append(val[a[1]] and val[a[2]])
        elif a[0] == 'or': val.append(val[a[1]] or val[a[2]])
        else: val.append(inp_val(a, p))
    return val

def prune(nodes, out):
    """keep only nodes reachable from out; returns (nodes, out) reindexed"""
    keep = set(); st = [out]
    while st:
        i = st.pop()
        if i in keep: continue
        keep.add(i)
        if nodes[i][0] in ('and', 'or'): st += [nodes[i][1], nodes[i][2]]
    idx = {}; new = []
    for i, a in enumerate(nodes):
        if i not in keep: continue
        if a[0] in ('and', 'or'): new.append((a[0], idx[a[1]], idx[a[2]]))
        else: new.append(a)
        idx[i] = len(new) - 1
    return new, idx[out]

def from_cert(path):
    d = json.load(open(path))
    nodes = []; name = {}
    def leaf(s):
        if s in name: return name[s]
        if s[0] in 'QPx': a = (s[0], int(s[1:]))
        elif s == 'T': a = ('T',)
        else:
            u, v = s[1:].split('_'); a = (s[0], int(u), int(v))
        nodes.append(a); name[s] = len(nodes) - 1; return name[s]
    gate_idx = []
    for (l, r, op) in d['circuit']:
        li = gate_idx[int(l[1:])] if l[0] == 'g' else leaf(l)
        ri = gate_idx[int(r[1:])] if r[0] == 'g' else leaf(r)
        nodes.append((op, li, ri)); gate_idx.append(len(nodes) - 1)
    return d['k'], nodes, gate_idx[-1]

# grid construction of sp447 (tools/grid.py), copied
def grid(k, a):
    nodes = []
    def leaf(*x): nodes.append(x); return len(nodes) - 1
    def gate(op, i, j): nodes.append((op, i, j)); return len(nodes) - 1
    def nor_all(vs):
        ws = [leaf('V', vs[i], vs[i + 1]) for i in range(0, len(vs) - 1, 2)]
        if len(vs) % 2: ws.append(leaf('Q', vs[-1]))
        w = ws[0]
        for u in ws[1:]: w = gate('and', w, u)
        return w
    def not_t2(ws):
        if len(ws) < 2: return None
        nt = gate('or', ws[0], ws[1])
        if len(ws) == 2: return nt
        no = gate('and', ws[0], ws[1])
        for i in range(2, len(ws)):
            nt = gate('and', nt, gate('or', no, ws[i]))
            if i < len(ws) - 1: no = gate('and', no, ws[i])
        return nt
    rows = [list(range(i * k // a, (i + 1) * k // a)) for i in range(a)]
    b = max(len(r) for r in rows)
    cols = [[r[j] for r in rows if j < len(r)] for j in range(b)]
    nr = not_t2([nor_all(r) for r in rows]); nc = not_t2([nor_all(q) for q in cols])
    out = nr if nc is None else nc if nr is None else gate('and', nr, nc)
    return nodes, out

def analyse(label, k, nodes, out):
    nodes, out = prune(nodes, out)
    n = 3 * k; S = list(range(k)); w, w2 = k, k + 1
    ment = set()
    for a in nodes:
        if a[0] not in ('and', 'or', 'T'): ment |= set(a[1:])
    assert w not in ment and w2 not in ment, "w, w' not fresh"
    # correctness on all triples
    for t in itertools.combinations(range(n), 3):
        p = set(t)
        assert evaluate(nodes, p)[out] == (len(p & set(S)) <= 1), (label, t)
    gates = [i for i, a in enumerate(nodes) if a[0] in ('and', 'or')]
    leaves = [i for i, a in enumerate(nodes) if a[0] not in ('and', 'or')]
    g = len(gates)
    fo = [0] * len(nodes)
    for i in gates: fo[nodes[i][1]] += 1; fo[nodes[i][2]] += 1
    assert all(fo[i] >= 1 for i in range(len(nodes)) if i != out) and fo[out] == 0
    I = sum(fo[i] for i in leaves)
    R = sum(fo[i] - 1 for i in gates if i != out)
    vx = {x: evaluate(nodes, {x, w, w2}) for x in S}
    Z = {x: [h for h in range(len(nodes)) if not vx[x][h]] for x in S}
    Zh = {h: [x for x in S if not vx[x][h]] for h in range(len(nodes))}
    cp, rho, K2ok = {}, {}, True
    for x in S:
        v = vx[x]
        cp[x] = sum(1 for i in gates if nodes[i][0] == 'or' and v[nodes[i][1]] != v[nodes[i][2]])
        rho[x] = sum(1 for i in leaves if nodes[i][0] == 'R' and x in nodes[i][1:] and set(nodes[i][1:]) <= set(S))
        zs = set(Z[x])
        sigma = sum(1 for i in gates if nodes[i][1] in zs and nodes[i][2] in zs)
        rhs = sum(fo[h] for h in zs) - sum(1 for h in zs if h in gates) - sigma
        K2ok &= (cp[x] == rhs)
    c = {x: cp[x] + rho[x] for x in S}
    K1 = sum(2.0 ** -c[x] for x in S); K1lit = sum(2.0 ** -cp[x] for x in S)
    lit_rhs = sum(fo[h] for x in S for h in Z[x] if h in leaves) + sum((fo[h] - 1) * len(Zh[h]) for h in gates)
    ineq3lit = sum(cp.values()) <= lit_rhs
    sumc = sum(c.values())
    ineq3 = sumc <= 2 * I + k * R
    lb = I * (1 - 2 / k) + math.log2(k) - 1
    # walk / separation check: OR gates and R leaves (as y_u OR y_v)
    vxz = {}
    for x, z in itertools.combinations(S, 2): vxz[(x, z)] = evaluate(nodes, {x, z, w})
    walk = True
    for x, z in itertools.combinations(S, 2):
        ok = False
        for i in gates:
            if nodes[i][0] != 'or': continue
            a, b = nodes[i][1], nodes[i][2]
            if (vx[x][a] and not vx[x][b] and vx[z][b] and not vx[z][a]) or \
               (vx[x][b] and not vx[x][a] and vx[z][a] and not vx[z][b]):
                ok = True; break
        if not ok:
            ok = any(nodes[i][0] == 'R' and set(nodes[i][1:]) == {x, z} for i in leaves)
        walk &= ok
        assert vxz[(x, z)][out] is False and vx[x][out] is True
    print(f"{label:14s} k={k:2d} g={g:3d} I={I:3d} R={R:3d} g==I+R-1:{g == I + R - 1} I>=k:{I >= k} "
          f"K1={K1:.4f}<=1:{K1 <= 1 + 1e-12} K1lit={K1lit:.4f} K2:{K2ok} ineq3lit:{ineq3lit} "
          f"sum_c={sumc} 2I+kR={2 * I + k * R} ineq3:{ineq3} g>=I(1-2/k)+log2k-1={lb:.3f}:{g >= lb - 1e-9} "
          f"bound k+log2k-3={k + math.log2(k) - 3:.3f} walk:{walk}", flush=True)
    return dict(K1=K1 <= 1 + 1e-12, K2=K2ok, ineq3=ineq3, ineq3lit=ineq3lit, K1lit=K1lit <= 1 + 1e-12,
                slot=g == I + R - 1, Ik=I >= k, lb=g >= lb - 1e-9, walk=walk)

if __name__ == "__main__":
    certdir, kmax = sys.argv[1], int(sys.argv[2])
    res = []
    for f in sorted(os.listdir(certdir)):
        if not f.endswith('.json'): continue
        d = json.load(open(os.path.join(certdir, f)))
        if d.get('result') != 'SAT': continue
        k, nodes, out = from_cert(os.path.join(certdir, f))
        res.append(analyse(f[:-5], k, nodes, out))
    for k in range(4, kmax + 1):
        best = min((grid(k, a) for a in range(2, k // 2 + 1)),
                   key=lambda no: sum(1 for x in prune(*no)[0] if x[0] in ('and', 'or')))
        res.append(analyse(f"grid", k, *best))
    for key in res[0]:
        bad = sum(1 for r in res if not r[key])
        print(f"SUMMARY {key}: holds in {len(res) - bad}/{len(res)} circuits")
