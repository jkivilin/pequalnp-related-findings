#!/usr/bin/env python3
"""SP424 copy of sp402's glue5.py with one addition (GLUE_ROWS, see problem()).
SP402: least two-slice ("glue") circuit size for A = K_n minus S, |S| = k, in sp371's model 2
at weight 2. Own encoding, self-contained (needs python-sat only).

Rows: all points of weight 2 and 3. Target: 1 on pairs avoiding S and on triples with at most
one element of S. Free inputs: x_i, P_i = Thr_2(x - x_i), Q_i = Thr_3(x - x_i), T = Thr_3(x),
and Thr_j(x - x_i - x_k) for j = 1, 2, 3. Gates: AND, OR of fan-in 2.

For a given size s the question "is there a circuit with exactly s gates, every gate but the
last one used" is solved by SAT on a SUBSET of the rows (CEGAR): a model is decoded,
evaluated on all rows, and violated rows are added; UNSAT on a subset is UNSAT on all rows.
Symmetry breaking (sound, argued in NOTES): left index < right index in every gate; the
right indices of consecutive gates are non-decreasing (a co-lexicographic normal form
exists for every circuit); and vertex signatures are sorted inside S and outside S (see
Enc.symmetry; switched off by GLUE_NOSYM=1).
Usage: glue5.py K N S OUTDIR [SEED] [CAP_SECONDS]
Writes OUTDIR/k{K}_n{N}_s{S}.json; on UNSAT also the final CNF (.cnf) and, from a fresh
solver run on that CNF, CaDiCaL's DRUP proof (.drup). The proof is not checked here.
"""
import hashlib, json, os, random, sys, time
from itertools import combinations
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def problem(k, n):
    rows = [frozenset(c) for c in combinations(range(n), 2)] + \
           [frozenset(c) for c in combinations(range(n), 3)]
    # SP424: GLUE_ROWS=3 keeps the triples only (the triple slice Lb2 of sp406), =2 the pairs only
    if os.environ.get("GLUE_ROWS") in ("2", "3"):
        rows = [r for r in rows if len(r) == int(os.environ["GLUE_ROWS"])]
    S = set(range(k))
    target = [1 if (len(r) == 2 and not (r & S)) or (len(r) == 3 and len(r & S) <= 1) else 0
              for r in rows]
    names, wires = [], []
    def add(name, f):
        names.append(name); wires.append([1 if f(r) else 0 for r in rows])
    for i in range(n): add(f"x{i}", lambda r, i=i: i in r)
    for i in range(n): add(f"P{i}", lambda r, i=i: len(r - {i}) >= 2)
    for i in range(n): add(f"Q{i}", lambda r, i=i: len(r - {i}) >= 3)
    add("T", lambda r: len(r) >= 3)
    for i, j in combinations(range(n), 2):
        for th, nm in ((1, "U"), (2, "R"), (3, "V")):
            add(f"{nm}{i}_{j}", lambda r, i=i, j=j, th=th: len(r - {i, j}) >= th)
    seen, keepn, keepw = set(), [], []
    for nm, w in zip(names, wires):
        t = tuple(w)
        if len(set(w)) > 1 and t not in seen:
            seen.add(t); keepn.append(nm); keepw.append(w)
    return rows, target, keepn, keepw

def evaluate(circ, wires, nrows):
    vals = [list(w) for w in wires]
    for (j, k, op) in circ:
        a, b = vals[j], vals[k]
        vals.append([x & y for x, y in zip(a, b)] if op == "and" else [x | y for x, y in zip(a, b)])
    return vals[-1]

class Enc:
    def __init__(self, m, s):
        self.m, self.s, self.pool, self.clauses = m, s, IDPool(), []
        p = self.pool
        self.sl = lambda g, j: p.id(("sl", g, j))
        self.sr = lambda g, j: p.id(("sr", g, j))
        self.typ = lambda g: p.id(("a", g))
        self.val = lambda g, t: p.id(("v", g, t))
        self.lv = lambda g, t: p.id(("l", g, t))
        self.rv = lambda g, t: p.id(("r", g, t))
        self.ge = lambda g, j: p.id(("ge", g, j))
        self.used = lambda j: p.id(("u", j))
    def symmetry(self, names, k, n):
        """Vertex symmetry Sym(S) x Sym(outside). For a vertex v let sig(v) be the 0/1 vector
        (x_v used, P_v used, Q_v used, some U with v used, some R with v used, some V with v
        used), where 'used' means: is an input of some gate. Relabelling the vertices inside S
        and inside the outside set maps correct circuits to correct circuits and permutes the
        signatures, so some relabelling makes sig non-increasing (lexicographically) along
        0..k-1 and along k..n-1. Gate order is then re-normalized, which does not change which
        inputs are used."""
        m, s, cl, p = self.m, self.s, self.clauses, self.pool
        for j in range(m):
            lits = [self.sl(h, j) for h in range(max(m, j + 2), m + s)] + \
                   [self.sr(h, j) for h in range(max(m, j + 1), m + s) if j >= 1]
            for l in lits: cl.append([-l, self.used(j)])
            cl.append([-self.used(j)] + lits)
        idx = {nm: j for j, nm in enumerate(names)}
        def sig(v):
            out = []
            for pre in ("x", "P", "Q"):
                nm = f"{pre}{v}"
                out.append(self.used(idx[nm]) if nm in idx else None)
            for pre in ("U", "R", "V"):
                js = [idx[nm] for w in range(n) if w != v
                      for nm in [f"{pre}{min(v, w)}_{max(v, w)}"] if nm in idx]
                if js:
                    a = p.id(("sig", pre, v))
                    for j in js: cl.append([-self.used(j), a])
                    cl.append([-a] + [self.used(j) for j in js])
                    out.append(a)
                else:
                    out.append(None)
            return out
        sigs = [sig(v) for v in range(n)]
        for (lo, hi) in ((0, k), (k, n)):
            for v in range(lo, hi - 1):
                A, B = sigs[v], sigs[v + 1]
                assert [x is None for x in A] == [x is None for x in B]
                pairs = [(a, b) for a, b in zip(A, B) if a is not None]
                # A >= B lexicographically: eq_t = "the first t coordinates agree"
                eq_prev = None
                for t, (a, b) in enumerate(pairs):
                    # if all earlier coordinates agree then not (a = 0 and b = 1)
                    cl.append(([-eq_prev] if eq_prev else []) + [a, -b])
                    eq = p.id(("eq", v, t))
                    # eq -> eq_prev, eq -> (a <-> b); eq_prev and (a <-> b) -> eq
                    if eq_prev: cl.append([-eq, eq_prev])
                    cl += [[-eq, -a, b], [-eq, a, -b]]
                    base = ([-eq_prev] if eq_prev else [])
                    cl += [base + [-a, -b, eq], base + [a, b, eq]]
                    eq_prev = eq
    def structure(self):
        m, s, cl = self.m, self.s, self.clauses
        for g in range(m, m + s):
            # left input among 0..g-2, right input among 1..g-1, left < right
            cl.extend(CardEnc.equals(lits=[self.sl(g, j) for j in range(g - 1)], bound=1,
                                     vpool=self.pool, encoding=EncType.seqcounter).clauses)
            cl.extend(CardEnc.equals(lits=[self.sr(g, j) for j in range(1, g)], bound=1,
                                     vpool=self.pool, encoding=EncType.seqcounter).clauses)
            # ge(g, j) <-> right index >= j, for j = 1..g-1
            for j in range(1, g):
                cl.append([-self.sr(g, j), self.ge(g, j)])
                if j + 1 < g:
                    cl.append([-self.ge(g, j + 1), self.ge(g, j)])
                    cl.append([-self.sr(g, j), -self.ge(g, j + 1)])
                cl.append([-self.ge(g, j)] + [self.sr(g, i) for i in range(j, g)])
            # left < right: left = j forces right >= j + 1
            for j in range(g - 1):
                cl.append([-self.sl(g, j), self.ge(g, j + 1)])
            if g != m + s - 1:
                cl.append([self.sl(h, g) for h in range(g + 2, m + s)] +
                          [self.sr(h, g) for h in range(g + 1, m + s)])
        # right indices non-decreasing along the gate order
        for g in range(m, m + s - 1):
            for j in range(2, g):
                cl.append([-self.ge(g, j), self.ge(g + 1, j)])
    def row(self, t, wirevals, tgt):
        """Clauses for one row; wirevals[j] = value of input j on this row."""
        m, s, cl = self.m, self.s, []
        for g in range(m, m + s):
            for (sel, xv, lo, hi) in ((self.sl, self.lv, 0, g - 1), (self.sr, self.rv, 1, g)):
                for j in range(lo, hi):
                    if j < m:
                        cl.append([-sel(g, j), xv(g, t) if wirevals[j] else -xv(g, t)])
                    else:
                        cl.append([-sel(g, j), -xv(g, t), self.val(j, t)])
                        cl.append([-sel(g, j), xv(g, t), -self.val(j, t)])
            v, a, b, ty = self.val(g, t), self.lv(g, t), self.rv(g, t), self.typ(g)
            cl += [[-ty, -v, a], [-ty, -v, b], [-ty, v, -a, -b],
                   [ty, v, -a], [ty, v, -b], [ty, -v, a, b]]
        last = m + s - 1
        cl.append([self.val(last, t) if tgt else -self.val(last, t)])
        return cl
    def decode(self, model):
        mod = set(l for l in model if l > 0)
        circ = []
        for g in range(self.m, self.m + self.s):
            (j,) = [j for j in range(g - 1) if self.sl(g, j) in mod]
            (k,) = [k for k in range(1, g) if self.sr(g, k) in mod]
            circ.append((j, k, "and" if self.typ(g) in mod else "or"))
        return circ

def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def main():
    k, n, s, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 402
    cap = float(sys.argv[6]) if len(sys.argv) > 6 else 1e18
    os.makedirs(out, exist_ok=True)
    base = os.path.join(out, f"k{k}_n{n}_s{s}")
    rows, target, names, wires = problem(k, n)
    m, R = len(wires), len(rows)
    if target in wires:
        # size 0: the target is one of the inputs (e.g. k = 2, where it is R0_1)
        rec = dict(k=k, n=n, s=s, inputs=m, rows=R, result="SIZE0",
                   circuit=names[wires.index(target)])
        with open(base + ".json", "w") as f: json.dump(rec, f, indent=1)
        print(json.dumps(rec), flush=True)
        return
    rng = random.Random(seed)
    order = list(range(R)); rng.shuffle(order)
    active = order[:24]
    enc = Enc(m, s); enc.structure()
    if os.environ.get('GLUE_NOSYM') != '1':
        enc.symmetry(names, k, n)
    allcl = list(enc.clauses)
    t0 = time.time()
    rec = dict(k=k, n=n, s=s, inputs=m, rows=R, seed=seed, rounds=0)
    solver = Solver(name="cadical195", bootstrap_with=allcl)
    for t in active:
        c = enc.row(t, [w[t] for w in wires], target[t]); allcl += c; solver.append_formula(c)
    while True:
        rec["rounds"] += 1
        if time.time() - t0 > cap:
            rec.update(result="open", active=len(active), sec=round(time.time() - t0, 1)); break
        r = solver.solve()
        if not r:
            rec.update(result="UNSAT", active=len(active), active_rows=sorted(active),
                       sec=round(time.time() - t0, 1)); break
        circ = enc.decode(solver.get_model())
        outv = evaluate(circ, wires, R)
        bad = [t for t in range(R) if outv[t] != target[t]]
        assert not any(t in set(active) for t in bad), "model violates an active row"
        if not bad:
            pretty = [(names[j] if j < m else f"g{j - m}", names[kk] if kk < m else f"g{kk - m}", op)
                      for (j, kk, op) in circ]
            rec.update(result="SAT", circuit=pretty, active=len(active),
                       sec=round(time.time() - t0, 1)); break
        rng.shuffle(bad)
        for t in bad[:8]:
            active.append(t)
            c = enc.row(t, [w[t] for w in wires], target[t]); allcl += c; solver.append_formula(c)
        print(f"round {rec['rounds']} active {len(active)} bad {len(bad)} "
              f"sec {time.time() - t0:.0f}", flush=True)
    solver.delete()
    if rec["result"] == "UNSAT":
        cnf = CNF(from_clauses=allcl); cnf.to_file(base + ".cnf")
        t1 = time.time()
        with Solver(name="cadical195", bootstrap_with=allcl, with_proof=True) as s2:
            assert s2.solve() is False, "fresh run disagrees"
            proof = s2.get_proof()
        with open(base + ".drup", "w") as f:
            for line in proof: f.write(line + "\n")
        rec.update(cnf_vars=cnf.nv, cnf_clauses=len(allcl), cnf_sha256=sha(base + ".cnf"),
                   proof_lines=len(proof), proof_bytes=os.path.getsize(base + ".drup"),
                   proof_sha256=sha(base + ".drup"), proof_sec=round(time.time() - t1, 1))
    with open(base + ".json", "w") as f: json.dump(rec, f, indent=1)
    print(json.dumps({a: b for a, b in rec.items() if a != "active_rows"}), flush=True)

if __name__ == "__main__":
    main()
