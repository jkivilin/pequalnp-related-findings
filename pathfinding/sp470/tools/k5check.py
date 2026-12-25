#!/usr/bin/env python3
"""SP470 S3 on K5, light checks (no solver): (1) the generaliser at n = 6 writes byte-identical CNFs to sp466's clauses() for the control function;
(2) per k, whether TRI5 is constant on weight k (then the k-slice is a pure threshold); (3) the hand formulas (TRI5 depth 6, Th2 of 10 depth 6)."""
import sys, os, hashlib, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k5lib as L
WORK = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); ROOT = os.path.dirname(WORK)
sys.path.insert(0, os.path.join(ROOT, "sp466", "tools") if os.path.isdir(os.path.join(ROOT, "sp466")) else os.path.join(ROOT, "side-project466_workdir", "tools"))
import gen_t07_cnf as G

out = {}
TT = int(L.CTL6_HEX, 16)
tmp = os.path.join(WORK, "out", "k5", "tmp"); os.makedirs(tmp, exist_ok=True)
for D in (3, 4):
    for mono in (False, True):
        nv, cl = G.clauses(TT, 6, D, mono)
        ref = ("p cnf %d %d\n" % (nv, len(cl)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cl)).encode()
        p = os.path.join(tmp, "c6chk.cnf")
        nv2, nc2, sha = L.write_cnf(TT, 6, D, mono, p); os.remove(p)
        out["sp466_identical_d%d_%s" % (D, "mono" if mono else "dm")] = (hashlib.sha256(ref).hexdigest() == sha, sha[:16])
for k in range(11):
    layer = [t for t in range(1024) if L.popcount(t) == k]
    ntri = sum(1 for t in layer if L.tri5(t))
    kind = "genuine" if 0 < ntri < len(layer) else ("threshold >= %d" % (k + 1) if ntri == 0 else "threshold >= %d" % k)
    out["slice%d" % k] = dict(graphs=len(layer), with_triangle=ntri, kind=kind)
H = L.tri5_hand()
TT5 = L.func("tri5")[0]
out["tri5_hand"] = dict(depth=L.depth(H), leaves=L.leaves(H), monotone=not L.has_neg(H, 10), eval_ok=L.ev_all(H, 10) == TT5 == L.ev_rowwise(H, 10),
                        formula=L.show(H, L.ENAME))
# Th2 of 10 by bit covering: OR over bits b of (OR of x_i with bit b of i set) AND (OR of the others); every pair of indices differs in a bit.
terms = []
for b in range(4):
    A = [('l', 2 * i) for i in range(10) if (i >> b) & 1]; B = [('l', 2 * i) for i in range(10) if not (i >> b) & 1]
    terms.append(('&', L.balanced('|', A), L.balanced('|', B)))
T2 = L.balanced('|', terms)
out["th2_hand"] = dict(depth=L.depth(T2), leaves=L.leaves(T2), eval_ok=L.ev_all(T2, 10) == L.func("th2")[0] == L.ev_rowwise(T2, 10))
for k, v in out.items(): print(k, json.dumps(v))
