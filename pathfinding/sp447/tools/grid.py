#!/usr/bin/env python3
"""Triple-slice model (sp406/sp422/sp431): grid circuits for f(t) = [|t & S| <= 1] on triples t.
Self-contained; run with python3 -I. Builds the circuit from the model's inputs Q_v, R_uv, V_uv with AND/OR gates
only, checks it on ALL triples of n = 3k vertices, and prints its gate count next to 2k - 5 + k % 2.
Construction (in z_v = [v in t]): T2(z) = T2(row ORs) OR T2(column ORs) for S laid out in an a x b grid; the model
gives NOT(z_u OR z_v) = V_uv, NOT(z_u AND z_v) = R_uv, NOT z_v = Q_v as inputs, so the circuit for f = NOT T2 is the
De Morgan dual (AND <-> OR) on those inputs; the script builds that dual directly."""
import sys, itertools
class C:
    def __init__(s): s.nodes = []          # ('Q',v) | ('R',u,v) | ('V',u,v) | ('and',i,j) | ('or',i,j)
    def leaf(s, *a): s.nodes.append(a); return len(s.nodes) - 1
    def gate(s, op, i, j): s.nodes.append((op, i, j)); return len(s.nodes) - 1
    def size(s): return sum(1 for a in s.nodes if a[0] in ('and', 'or'))
    def ev(s, t, out):
        val = []
        for a in s.nodes:
            if a[0] == 'Q': val.append(a[1] not in t)
            elif a[0] == 'R': val.append(not (a[1] in t and a[2] in t))
            elif a[0] == 'V': val.append(a[1] not in t and a[2] not in t)
            elif a[0] == 'and': val.append(val[a[1]] and val[a[2]])
            else: val.append(val[a[1]] or val[a[2]])
        return val[out]
def nor_all(c, vs):
    """wire computing NOT OR_{v in vs} z_v = AND of V-pairs (and one Q if odd)"""
    ws = [c.leaf('V', vs[i], vs[i + 1]) for i in range(0, len(vs) - 1, 2)]
    if len(vs) % 2: ws.append(c.leaf('Q', vs[-1]))
    w = ws[0]
    for u in ws[1:]: w = c.gate('and', w, u)
    return w
def not_t2(c, ws):
    """ws: wires n_i = NOT r_i. Returns a wire for NOT T2(r) (None if fewer than 2), 3m - 5 gates."""
    if len(ws) < 2: return None
    nt = c.gate('or', ws[0], ws[1])                      # NOT (r1 AND r2)
    if len(ws) == 2: return nt
    no = c.gate('and', ws[0], ws[1])                     # NOT (r1 OR r2)
    for i in range(2, len(ws)):
        nt = c.gate('and', nt, c.gate('or', no, ws[i]))  # NOT(t OR (o AND r_i))
        if i < len(ws) - 1: no = c.gate('and', no, ws[i])
    return nt
def grid(k, a):
    """rows: a consecutive blocks of sizes as equal as possible; columns: residues within blocks"""
    c = C(); rows = [list(range(i * k // a, (i + 1) * k // a)) for i in range(a)]
    b = max(len(r) for r in rows)
    cols = [[r[j] for r in rows if j < len(r)] for j in range(b)]
    nr = not_t2(c, [nor_all(c, r) for r in rows]); nc = not_t2(c, [nor_all(c, q) for q in cols])
    out = nr if nc is None else nc if nr is None else c.gate('and', nr, nc)
    return c, out
def check(k, c, out):
    n = 3 * k
    for t in itertools.combinations(range(n), 3):
        ts = set(t)
        if c.ev(ts, out) != (sum(1 for v in t if v < k) <= 1): return False
    return True
if __name__ == "__main__":
    kmax = int(sys.argv[1])
    for k in range(4, kmax + 1):
        best = None
        for a in range(2, k // 2 + 1):
            c, out = grid(k, a)
            if best is None or c.size() < best[0]: best = (c.size(), a, c, out)
        s, a, c, out = best
        ok = check(k, c, out)
        old = 2 * k - 5 + k % 2
        print(f"k={k:2d} grid rows={a} gates={s:3d} correct_on_all_triples(n={3*k})={ok}  2k-5+k%2={old}  {'BELOW' if s < old else ''}", flush=True)
