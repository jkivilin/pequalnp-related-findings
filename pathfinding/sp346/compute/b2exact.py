"""Exact circuit size over the full binary basis B2 by SAT (own encoding).

Usage: b2exact.py N TABLE_HEX [--solver NAME] [--max S] [--min S] [--no-order] [--first01] [--json OUT]

--no-order drops symmetry breaking (d), for cross-checks.
--first01 (symmetric f only) makes the first gate read x0 and x1. Soundness: rename the inputs of a smallest
circuit so that some input-only gate reads (x0, x1), then take the topological order (output last) whose
sequence of input pairs is lexicographically least. It satisfies (d), since swapping an out-of-order
independent adjacent pair lowers the sequence, and it starts with a (x0, x1) gate, the least pair.

TABLE_HEX: truth table, bit t = f(row t), row t has x_i = bit i of t (the hub's tableIndex).
For each size s from --min upward, asks: is there a circuit of exactly s gates (output = last gate)?
SAT gives a circuit, re-checked by plain evaluation on every row. UNSAT at s means no circuit with s gates,
hence (with the smaller sizes also UNSAT) none with fewer than s+1 gates. A solver UNSAT is not a certificate.

Model = PEqualNP.MetaComplexity.HasBinarySize (every gate counts; false = 0 gates; x_i = 0 gates;
not x_i and true = 1 gate). For a function that is neither constant nor a literal the encoding adds
symmetry breaking that keeps at least one smallest circuit:
 (a) every non-output gate has op(0,0) = 0 (negations pushed into readers),
 (b) every gate depends on both arguments,
 (c) every non-output gate is read by a later gate,
 (d) adjacent independent non-output gates are ordered by their input pair.
"""
import itertools
import json
import sys

from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def table_bits(n, hexstr):
    T = int(hexstr, 16)
    if T >> (1 << n):
        raise SystemExit("table too long")
    return [(T >> t) & 1 for t in range(1 << n)]


def trivial_size(n, f):
    rows = 1 << n
    if all(v == 0 for v in f):
        return 0, "const0"
    if all(v == 1 for v in f):
        return 1, "const1"
    for i in range(n):
        if all(f[t] == (t >> i) & 1 for t in range(rows)):
            return 0, "x%d" % i
        if all(f[t] == 1 - ((t >> i) & 1) for t in range(rows)):
            return 1, "not x%d" % i
    return None, None


DEGENERATE = [(0, 0, 0, 0), (1, 1, 1, 1), (0, 0, 1, 1), (1, 1, 0, 0), (0, 1, 0, 1), (1, 0, 1, 0)]


def encode(n, f, s, order=True, first01=False):
    rows = 1 << n
    pool = IDPool()
    cl = []
    gates = range(n, n + s)
    last = n + s - 1

    def val(g, t):
        return pool.id(("v", g, t))

    def op(g, pq):
        return pool.id(("o", g, pq))

    def sel(g, j, k):
        return pool.id(("s", g, j, k))

    pairs = {g: [(j, k) for j in range(g) for k in range(j + 1, g)] for g in gates}
    for g in gates:
        lits = [sel(g, j, k) for (j, k) in pairs[g]]
        enc = CardEnc.equals(lits=lits, bound=1, vpool=pool, encoding=EncType.seqcounter)
        cl.extend(enc.clauses)
        for (j, k) in pairs[g]:
            sv = sel(g, j, k)
            for t in range(rows):
                for p in (0, 1):
                    for q in (0, 1):
                        base = [-sv]
                        ok = True
                        for (w, b) in ((j, p), (k, q)):
                            if w < n:
                                if ((t >> w) & 1) != b:
                                    ok = False
                                    break
                            else:
                                base.append(-val(w, t) if b else val(w, t))
                        if not ok:
                            continue
                        o = op(g, 2 * p + q)
                        cl.append(base + [-val(g, t), o])
                        cl.append(base + [val(g, t), -o])
        # (b) non-degenerate
        for d in DEGENERATE:
            cl.append([(-op(g, i) if d[i] else op(g, i)) for i in range(4)])
        if g != last:
            # (a) normalized
            cl.append([-op(g, 0)])
            # (c) read later
            readers = [sel(h, j, k) for h in range(g + 1, n + s) for (j, k) in pairs[h] if g in (j, k)]
            cl.append(readers)
    # (d) ordering of adjacent independent gates (not involving the output gate)
    for g in range(n, last - 1 if order else n):
        h = g + 1
        for (a, b) in pairs[g]:
            for (c, d) in pairs[h]:
                if g in (c, d):
                    continue
                if (c, d) < (a, b):
                    cl.append([-sel(g, a, b), -sel(h, c, d)])
    if first01 and s >= 2:
        cl.append([sel(n, 0, 1)])
    for t in range(rows):
        cl.append([val(last, t) if f[t] else -val(last, t)])
    return pool, cl, pairs


def decode(n, s, pool, model, pairs):
    m = set(l for l in model if l > 0)
    circ = []
    for g in range(n, n + s):
        jk = [(j, k) for (j, k) in pairs[g] if pool.id(("s", g, j, k)) in m]
        assert len(jk) == 1
        ops = [1 if pool.id(("o", g, i)) in m else 0 for i in range(4)]
        circ.append((jk[0][0], jk[0][1], ops))
    return circ


def evaluate(n, circ, t):
    w = [(t >> i) & 1 for i in range(n)]
    for (j, k, ops) in circ:
        w.append(ops[2 * w[j] + w[k]])
    return w[-1]


def main():
    args = sys.argv[1:]
    n = int(args[0])
    f = table_bits(n, args[1])
    solver = "cadical195"
    smax = 20
    smin = 1
    out = None
    order = True
    first01 = False
    i = 2
    while i < len(args):
        if args[i] == "--solver":
            solver = args[i + 1]; i += 2
        elif args[i] == "--max":
            smax = int(args[i + 1]); i += 2
        elif args[i] == "--min":
            smin = int(args[i + 1]); i += 2
        elif args[i] == "--first01":
            first01 = True; i += 1
        elif args[i] == "--no-order":
            order = False; i += 1
        elif args[i] == "--json":
            out = args[i + 1]; i += 2
        else:
            raise SystemExit("bad arg " + args[i])
    triv, what = trivial_size(n, f)
    rec = {"n": n, "table": args[1], "solver": solver, "order": order, "first01": first01}
    if triv is not None:
        rec.update({"size": triv, "trivial": what, "exact": True, "unsat_below": list(range(0, triv))})
        print(json.dumps(rec)); return
    unsat = []
    for s in range(max(1, smin), smax + 1):
        pool, cl, pairs = encode(n, f, s, order, first01)
        with Solver(name=solver, bootstrap_with=cl) as S:
            ok = S.solve()
            if ok:
                circ = decode(n, s, pool, S.get_model(), pairs)
                assert all(evaluate(n, circ, t) == f[t] for t in range(1 << n)), "decoded circuit wrong"
                rec.update({"size": s, "circuit": circ, "unsat_sizes": unsat,
                            "exact": unsat == list(range(max(1, smin), s)) and smin <= 1})
                break
            unsat.append(s)
            print("UNSAT n=%d s=%d" % (n, s), file=sys.stderr, flush=True)
    else:
        rec.update({"size": None, "unsat_sizes": unsat})
    print(json.dumps(rec))
    if out:
        with open(out, "w") as fh:
            json.dump(rec, fh)


if __name__ == "__main__":
    main()
