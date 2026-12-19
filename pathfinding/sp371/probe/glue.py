"""Project 371, experiment E1: does gluing two slices monotonically cost more than the slices?

Usage: glue.py N A TAG AHEX BHEX OUTDIR [--max S] [--cap SECONDS]

Instance: n variables, weight a, a set AS of weight-a points (f = 1 there, 0 on the other weight-a
points) and a set BS of weight-(a+1) points containing every weight-(a+1) point above a point of
AS. AHEX / BHEX: bit number r is the r-th point of the slice in increasing integer order.

Three exact sizes, all for circuits of AND/OR gates of fan-in two with these inputs FREE:
  L_a   : care rows = the weight-a slice; inputs x_i and NOT x_i.  (De Morgan size of f on the
          slice, don't care elsewhere. On one slice NOT x_i is the threshold Thr_a(x without x_i).)
  L_a+1 : the same on the weight-(a+1) slice.
  B2    : (with --two) as B, plus the thresholds with two variables removed,
          Thr_j(x without x_i, x_k), j = a-1, a, a+1. Result key "glue2". On one slice these
          are free two-literal gates (e.g. NOT x_i AND NOT x_k), so the fair baseline in this
          model is the slice size with the same wires: keys "La2", "Lb2". B2 >= max(La2, Lb2).
  B     : care rows = both slices; inputs x_i, P_i = Thr_a(x without x_i),
          Q_i = Thr_{a+1}(x without x_i), T = Thr_{a+1}(x).  All monotone in x, so a circuit over
          them is a monotone circuit with free thresholds. (All other thresholds are constant on
          the two slices.) Correctness is required on the care rows only.
On slice a: P_i = NOT x_i, Q_i = 0, T = 0. On slice a+1: P_i = 1, Q_i = NOT x_i, T = 1. Hence
B >= max(L_a, L_a+1). The question is how B compares with L_a + L_a+1.

Method: SAT, own encoding (as in 348's monoexact.py, generalized to arbitrary free input wires and
a set of care rows). For s = 1, 2, ...: is there a circuit of exactly s gates whose last gate
agrees with the target on the care rows? SAT answers are decoded and re-evaluated. UNSAT for all
smaller s means the size is exact; a solver UNSAT is a complete search, not a checked certificate.
A size whose run exceeds the cap is "open"; later sizes then get at most 60 s; the result is then
only an upper bound with the refuted sizes listed. Solver: CaDiCaL 1.9.5 through PySAT
(name "cadical195"), default options, interrupted by a timer.
"""
import json, sys, threading, time
from itertools import combinations
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def slice_points(n, w):
    return [t for t in range(1 << n) if bin(t).count("1") == w]


def solve_exact(wires, target, smax, cap):
    """wires: list of tuples of bits over the care rows (free inputs). target: tuple of bits.
    Returns dict(size, refuted, open, circuit)."""
    R = len(target)
    res = {"size": None, "refuted": [], "open": [], "circuit": None, "inputs": None}
    # drop constant and duplicate wires
    uniq = []
    for w in wires:
        if len(set(w)) > 1 and w not in uniq:
            uniq.append(w)
    res["inputs"] = len(uniq)
    if len(set(target)) <= 1 or target in uniq:
        res["size"] = 0
        return res
    m = len(uniq)
    for s in range(1, smax + 1):
        pool = IDPool(); cl = []
        last = m + s - 1
        val = lambda g, t: pool.id(("v", g, t))
        typ = lambda g: pool.id(("a", g))
        sel = lambda g, j, k: pool.id(("s", g, j, k))
        pairs = {g: [(j, k) for j in range(g) for k in range(j + 1, g)] for g in range(m, m + s)}
        for g in range(m, m + s):
            cl.extend(CardEnc.equals(lits=[sel(g, j, k) for (j, k) in pairs[g]], bound=1,
                                     vpool=pool, encoding=EncType.seqcounter).clauses)
            for (j, k) in pairs[g]:
                sv = sel(g, j, k)
                for t in range(R):
                    def lit(w, pos):
                        if w < m:
                            return None if uniq[w][t] == pos else False
                        return val(w, t) if pos else -val(w, t)
                    v = val(g, t)
                    for (a_typ, clauses) in (
                            (typ(g), [[-v, (j, 1)], [-v, (k, 1)], [v, (j, 0), (k, 0)]]),
                            (-typ(g), [[v, (j, 0)], [v, (k, 0)], [-v, (j, 1), (k, 1)]])):
                        for c in clauses:
                            out = [-sv, -a_typ]; sat = False
                            for x in c:
                                if isinstance(x, tuple):
                                    l = lit(x[0], x[1])
                                    if l is None:
                                        sat = True; break
                                    if l is False:
                                        continue
                                    out.append(l)
                                else:
                                    out.append(x)
                            if not sat:
                                cl.append(out)
            if g != last:
                cl.append([sel(h, j, k) for h in range(g + 1, m + s) for (j, k) in pairs[h]
                           if g in (j, k)])
        for g in range(m, last - 1):
            h = g + 1
            for (a, b) in pairs[g]:
                for (c, d) in pairs[h]:
                    if g not in (c, d) and (c, d) < (a, b):
                        cl.append([-sel(g, a, b), -sel(h, c, d)])
        for t in range(R):
            cl.append([val(last, t) if target[t] else -val(last, t)])
        with Solver(name="cadical195", bootstrap_with=cl) as S:
            def stop():
                try:
                    S.interrupt()
                except Exception:
                    pass
            timer = threading.Timer(cap if not res["open"] else min(cap, 60.0), stop)
            timer.start()
            r = S.solve_limited(expect_interrupt=True)
            timer.cancel()
            if r is None:
                res["open"].append(s); continue
            if not r:
                res["refuted"].append(s); continue
            mod = set(l for l in S.get_model() if l > 0)
            circ = []
            for g in range(m, m + s):
                (j, k), = [(j, k) for (j, k) in pairs[g] if pool.id(("s", g, j, k)) in mod]
                circ.append((j, k, "and" if pool.id(("a", g)) in mod else "or"))
            for t in range(R):
                w = [u[t] for u in uniq]
                for (j, k, op) in circ:
                    w.append(w[j] & w[k] if op == "and" else w[j] | w[k])
                assert w[-1] == target[t], "decoded circuit wrong"
            res["size"] = s; res["circuit"] = circ
            break
    return res


def solve_lean(wires, target, smax, cap):
    """Same question as solve_exact with a smaller encoding: each gate has a left and a right
    input selector (left index < right index) and two auxiliary value variables per care row.
    Used for n = 7, where the pair encoding needs several GB. Checked against solve_exact on
    the n = 5, 6 families (probe/check_lean.py)."""
    R = len(target)
    res = {"size": None, "refuted": [], "open": [], "circuit": None, "inputs": None, "enc": "lean"}
    uniq = []
    for w in wires:
        if len(set(w)) > 1 and w not in uniq:
            uniq.append(w)
    res["inputs"] = len(uniq)
    if len(set(target)) <= 1 or target in uniq:
        res["size"] = 0
        return res
    m = len(uniq)
    for s in range(1, smax + 1):
        pool = IDPool(); cl = []
        last = m + s - 1
        val = lambda g, t: pool.id(("v", g, t))
        lv = lambda g, t: pool.id(("l", g, t))
        rv = lambda g, t: pool.id(("r", g, t))
        typ = lambda g: pool.id(("a", g))
        sl = lambda g, j: pool.id(("sl", g, j))
        sr = lambda g, j: pool.id(("sr", g, j))
        for g in range(m, m + s):
            for (sel, xv) in ((sl, lv), (sr, rv)):
                cl.extend(CardEnc.equals(lits=[sel(g, j) for j in range(g)], bound=1, vpool=pool,
                                         encoding=EncType.seqcounter).clauses)
                for j in range(g):
                    for t in range(R):
                        if j < m:
                            cl.append([-sel(g, j), xv(g, t) if uniq[j][t] else -xv(g, t)])
                        else:
                            cl.append([-sel(g, j), -xv(g, t), val(j, t)])
                            cl.append([-sel(g, j), xv(g, t), -val(j, t)])
            # left index < right index
            for j in range(g):
                for k in range(j + 1):
                    cl.append([-sl(g, j), -sr(g, k)])
            for t in range(R):
                v, a_, b_, ty = val(g, t), lv(g, t), rv(g, t), typ(g)
                cl += [[-ty, -v, a_], [-ty, -v, b_], [-ty, v, -a_, -b_],
                       [ty, v, -a_], [ty, v, -b_], [ty, -v, a_, b_]]
            if g != last:
                cl.append([sel(h, g) for h in range(g + 1, m + s) for sel in (sl, sr)])
        for t in range(R):
            cl.append([val(last, t) if target[t] else -val(last, t)])
        with Solver(name="cadical195", bootstrap_with=cl) as S:
            def stop():
                try:
                    S.interrupt()
                except Exception:
                    pass
            timer = threading.Timer(cap if not res["open"] else min(cap, 60.0), stop)
            timer.start()
            r = S.solve_limited(expect_interrupt=True)
            timer.cancel()
            if r is None:
                res["open"].append(s); continue
            if not r:
                res["refuted"].append(s); continue
            mod = set(l for l in S.get_model() if l > 0)
            circ = []
            for g in range(m, m + s):
                (j,) = [j for j in range(g) if sl(g, j) in mod]
                (k,) = [k for k in range(g) if sr(g, k) in mod]
                circ.append((j, k, "and" if typ(g) in mod else "or"))
            for t in range(R):
                w = [u[t] for u in uniq]
                for (j, k, op) in circ:
                    w.append(w[j] & w[k] if op == "and" else w[j] | w[k])
                assert w[-1] == target[t], "decoded circuit wrong"
            res["size"] = s; res["circuit"] = circ
            break
    return res


def build(n, a, AS, BS):
    """Returns the three problems as (wires, target)."""
    sa, sb = slice_points(n, a), slice_points(n, a + 1)
    for p in AS:
        for q in sb:
            if p & q == p:
                assert q in BS, "BS must contain the upper shadow of AS"
    bit = lambda t, i: (t >> i) & 1
    def de_morgan(rows, ones):
        wires = [tuple(bit(t, i) for t in rows) for i in range(n)]
        wires += [tuple(1 - bit(t, i) for t in rows) for i in range(n)]
        return wires, tuple(1 if t in ones else 0 for t in rows)
    rows = sa + sb
    wt = lambda t: bin(t).count("1")
    wires = [tuple(bit(t, i) for t in rows) for i in range(n)]
    wires += [tuple(1 if wt(t) - bit(t, i) >= a else 0 for t in rows) for i in range(n)]
    wires += [tuple(1 if wt(t) - bit(t, i) >= a + 1 else 0 for t in rows) for i in range(n)]
    wires += [tuple(1 if wt(t) >= a + 1 else 0 for t in rows)]
    ones = set(AS) | set(BS)
    tgt = tuple(1 if t in ones else 0 for t in rows)
    # second model: also the thresholds with two variables removed (the others are constant on
    # the two slices): Thr_j(x without x_i, x_k) for j = a-1, a, a+1
    wires2 = list(wires)
    for i in range(n):
        for k in range(i + 1, n):
            for j in (a - 1, a, a + 1):
                if j >= 1:
                    wires2.append(tuple(1 if wt(t) - bit(t, i) - bit(t, k) >= j else 0 for t in rows))
    return de_morgan(sa, set(AS)), de_morgan(sb, set(BS)), (wires, tgt), (wires2, tgt)


def main():
    a_ = sys.argv[1:]
    n = int(a_[0]); a = int(a_[1]); tag = a_[2]; AH = int(a_[3], 16); BH = int(a_[4], 16)
    outdir = a_[5]
    smax = int(a_[a_.index("--max") + 1]) if "--max" in a_ else 14
    cap = float(a_[a_.index("--cap") + 1]) if "--cap" in a_ else 300.0
    sa, sb = slice_points(n, a), slice_points(n, a + 1)
    AS = [p for r, p in enumerate(sa) if (AH >> r) & 1]
    BS = [p for r, p in enumerate(sb) if (BH >> r) & 1]
    pa, pb, pg, pg2 = build(n, a, AS, BS)
    two = "--two" in a_
    out = {"n": n, "a": a, "tag": tag, "A": a_[3], "B": a_[4], "nA": len(AS), "nB": len(BS),
           "cap": cap, "max": smax}
    plan = (("La", pa), ("Lb", pb), ("glue", pg))
    if two:
        # the slices in the second model: the same wires, care rows = one slice
        w2, t2 = pg2
        na = len(sa)
        plan += (("La2", ([w[:na] for w in w2], t2[:na])), ("Lb2", ([w[na:] for w in w2], t2[na:])),
                 ("glue2", pg2))
    for key, (wires, target) in plan:
        t0 = time.time()
        out[key] = (solve_lean if "--lean" in a_ else solve_exact)(wires, target, smax, cap)
        out[key]["seconds"] = round(time.time() - t0, 1)
        json.dump(out, open(f"{outdir}/{tag}.json", "w"))
    g = out["glue"]; la = out["La"]; lb = out["Lb"]
    print(tag, "La", la["size"], la["open"], "Lb", lb["size"], lb["open"], "B", g["size"], g["open"],
          flush=True)


if __name__ == "__main__":
    main()
