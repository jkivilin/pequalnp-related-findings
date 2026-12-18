"""Exact circuit sizes of f and of its n deletions (f with x_i := 0, i = 1..n), by SAT. Self-contained.

Circuit model: n input wires; gates AND(a, b), OR(a, b) (a < b earlier wires) and NOT(a); size = number
of gates; an output may be any wire (input or gate) or a constant, at no cost. With --mono, NOT is not
allowed. For s = 0, 1, ...: is there a circuit with exactly s gates computing all outputs? Every SAT
answer is decoded and re-evaluated on all rows. A value is exact when every smaller size is refuted by
the solver (a complete search, not a certificate). Symmetry breaking that keeps a smallest circuit:
every gate is an output or is read by a later gate.

Usage:
  deletions_exact.py list                       # print the job list (families below)
  deletions_exact.py run NAME N TABLE_HEX KIND OUTDIR [--mono] [--cap SECONDS] [--max S]
KIND: "f" (one output, f) or "del" (n outputs, the deletions of f).
TABLE_HEX: bit t = f(row t), row t has x_i = bit i of t.
"""
import itertools, json, random, sys, threading, time

# ---------------- families ----------------

def table(n, fn):
    return sum(fn(tuple((t >> i) & 1 for i in range(n))) << t for t in range(1 << n))

def upclose(mins):
    return lambda x: int(any(all(x[i] for i in m) for m in mins))

def family4():
    """The 20 permutation classes of monotone functions on 4 variables that depend on all 4
    (17 linear threshold classes, 3 not). Representative: least truth table in the class."""
    n = 4
    rows = list(itertools.product([0, 1], repeat=n))
    idx = {x: k for k, x in enumerate(rows)}
    def depends_all(T):
        return all(any(T[idx[x]] != T[idx[tuple(1 if j == i else x[j] for j in range(n))]]
                       for x in rows if x[i] == 0) for i in range(n))
    def canon(T):
        return min(tuple(T[idx[tuple(x[p[j]] for j in range(n))]] for x in rows)
                   for p in itertools.permutations(range(n)))
    ltf = set()
    for w in itertools.product(range(7), repeat=n):
        for t in range(sum(w) + 2):
            ltf.add(tuple(int(sum(a * b for a, b in zip(w, x)) >= t) for x in rows))
    ltf_c = set(canon(T) for T in ltf)
    mono = []
    for bits in range(1 << 16):
        T = tuple((bits >> k) & 1 for k in range(16))
        if all(T[idx[x]] <= T[idx[y]] for x in rows for y in rows
               if all(a <= b for a, b in zip(x, y))):
            mono.append(T)
    cls = sorted(set(canon(T) for T in mono if depends_all(T)))
    out = []
    for c, T in enumerate(cls):
        # truth table bit t: row with x_i = bit i of t
        tab = 0
        for t in range(16):
            x = tuple((t >> i) & 1 for i in range(n))
            tab |= T[idx[x]] << t
        kind = "ltf" if T in ltf_c else "nonltf"
        out.append((f"m4_{c:02d}_{kind}", 4, tab))
    return out

def family5():
    """The ten n = 5 functions of project 348's probe (same seed and generator)."""
    fs = []
    rng = random.Random(348)
    C5 = [[i, (i + 1) % 5] for i in range(5)]
    fs.append(("adjc5", upclose(C5)))
    fs.append(("pair5", upclose([[0, 1], [2, 3]])))
    fs.append(("mix5", upclose([[0, 1, 2], [2, 3], [3, 4], [0, 4]])))
    for r in range(7):
        mins = [sorted(rng.sample(range(5), rng.choice([2, 2, 3]))) for _ in range(rng.randint(3, 5))]
        fs.append((f"rnd5_{r}", upclose(mins)))
    return [(name, 5, table(5, fn)) for name, fn in fs]

# ---------------- SAT encoding ----------------

def encode(n, targets, s, mono):
    from pysat.formula import IDPool
    from pysat.card import CardEnc, EncType
    rows = 1 << n
    pool = IDPool()
    cl = []
    val = lambda g, t: pool.id(("v", g, t))
    opts = {}
    for g in range(n, n + s):
        o = [("and", j, k) for j in range(g) for k in range(j + 1, g)]
        o += [("or", j, k) for j in range(g) for k in range(j + 1, g)]
        if not mono:
            o += [("not", j, None) for j in range(g)]
        opts[g] = o
    ov = lambda g, o: pool.id(("o", g, o))
    outc = lambda m, c: pool.id(("out", m, c))

    def lit(w, t, pos):
        """literal for 'wire w on row t has value pos': None if true, False if false."""
        if w < n:
            return None if ((t >> w) & 1) == pos else False
        return val(w, t) if pos else -val(w, t)

    def add(clause):
        out = []
        for x in clause:
            if x is None:
                return
            if x is False:
                continue
            out.append(x)
        cl.append(out)

    for g in range(n, n + s):
        cl.extend(CardEnc.equals(lits=[ov(g, o) for o in opts[g]], bound=1, vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
        for o in opts[g]:
            sv = -ov(g, o)
            op, j, k = o
            for t in range(rows):
                v1, v0 = val(g, t), -val(g, t)
                if op == "and":
                    add([sv, v0, lit(j, t, 1)]); add([sv, v0, lit(k, t, 1)])
                    add([sv, v1, lit(j, t, 0), lit(k, t, 0)])
                elif op == "or":
                    add([sv, v1, lit(j, t, 0)]); add([sv, v1, lit(k, t, 0)])
                    add([sv, v0, lit(j, t, 1), lit(k, t, 1)])
                else:
                    add([sv, v1, lit(j, t, 1)]); add([sv, v0, lit(j, t, 0)])
    m_count = len(targets)
    choices = list(range(n + s)) + ["c0", "c1"]
    for m, T in enumerate(targets):
        cl.extend(CardEnc.equals(lits=[outc(m, c) for c in choices], bound=1, vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
        for c in choices:
            if c == "c0":
                if any(T[t] for t in range(rows)):
                    cl.append([-outc(m, c)])
            elif c == "c1":
                if not all(T[t] for t in range(rows)):
                    cl.append([-outc(m, c)])
            else:
                for t in range(rows):
                    add([-outc(m, c), lit(c, t, T[t])])
    # every gate is an output or is read later
    for g in range(n, n + s):
        uses = [ov(h, o) for h in range(g + 1, n + s) for o in opts[h] if g in (o[1], o[2])]
        uses += [outc(m, g) for m in range(m_count)]
        cl.append(uses)
    return pool, cl, opts, choices

def decode_check(n, targets, s, pool, model, opts, choices):
    m = set(l for l in model if l > 0)
    circ = []
    for g in range(n, n + s):
        (o,) = [o for o in opts[g] if pool.id(("o", g, o)) in m]
        circ.append(o)
    outs = []
    for k in range(len(targets)):
        (c,) = [c for c in choices if pool.id(("out", k, c)) in m]
        outs.append(c)
    for t in range(1 << n):
        w = [(t >> i) & 1 for i in range(n)]
        for (op, j, k) in circ:
            w.append(w[j] & w[k] if op == "and" else w[j] | w[k] if op == "or" else 1 - w[j])
        for k2, c in enumerate(outs):
            v = 0 if c == "c0" else 1 if c == "c1" else w[c]
            assert v == targets[k2][t], "decoded circuit wrong"
    return circ, outs

def run(name, n, tab, kind, outdir, mono, cap, smax, down=None, cap_step=None):
    """down = (lo, hi): upper-bound mode, sizes hi, hi-1, ..., lo, stopping at the first size that is
    refuted or times out (cap_step seconds each); "size" is then the smallest circuit found."""
    from pysat.solvers import Solver
    rows = 1 << n
    f = [(tab >> t) & 1 for t in range(rows)]
    if kind == "f":
        targets = [f]
    else:
        targets = []
        for i in range(n):
            targets.append([f[t & ~(1 << i)] for t in range(rows)])
    res = {"name": name, "n": n, "table": format(tab, "x"), "kind": kind, "mono": mono,
           "refuted": [], "open": [], "size": None, "circuit": None, "outputs": None,
           "cap_s": cap}
    t_start = time.time()
    fn = f"{outdir}/{name}_{kind}{'_mono' if mono else ''}.json"
    sizes = range(down[1], down[0] - 1, -1) if down else range(0, smax + 1)
    for s in sizes:
        left = cap - (time.time() - t_start)
        if down:
            left = min(left, cap_step)
        if left <= 0:
            break
        pool, cl, opts, choices = encode(n, targets, s, mono)
        with Solver(name="cadical195", bootstrap_with=cl) as S:
            def stop():
                try:
                    S.interrupt()
                except Exception:
                    pass
            timer = threading.Timer(left, stop)
            timer.start()
            r = S.solve_limited(expect_interrupt=True)
            timer.cancel()
            if r is None:
                res["open"].append(s)
                json.dump(res, open(fn, "w"))
                if down:
                    break
                continue
            if not r:
                res["refuted"].append(s)
                json.dump(res, open(fn, "w"))
                if down:
                    break
                continue
            circ, outs = decode_check(n, targets, s, pool, S.get_model(), opts, choices)
            res["size"] = s
            res["circuit"] = circ
            res["outputs"] = outs
            if down:
                json.dump(res, open(fn, "w"))
                continue
            break
    res["seconds"] = round(time.time() - t_start, 1)
    res["exact"] = (not down) and res["size"] is not None and res["refuted"] == list(range(res["size"]))
    json.dump(res, open(fn, "w"))
    print(name, kind, "mono" if mono else "gen", "size", res["size"], "exact", res["exact"],
          "refuted_max", max(res["refuted"]) if res["refuted"] else None, "open", res["open"],
          "sec", res["seconds"], flush=True)

def main():
    a = sys.argv[1:]
    if a[0] == "list":
        for name, n, tab in family4() + family5():
            print(name, n, format(tab, "x"))
        return
    if a[0] == "run":
        name, n, tab, kind, outdir = a[1], int(a[2]), int(a[3], 16), a[4], a[5]
        mono = "--mono" in a
        cap = float(a[a.index("--cap") + 1]) if "--cap" in a else 600.0
        smax = int(a[a.index("--max") + 1]) if "--max" in a else 40
        down = tuple(int(v) for v in a[a.index("--down") + 1].split(",")) if "--down" in a else None
        cap_step = float(a[a.index("--cap-step") + 1]) if "--cap-step" in a else 120.0
        run(name, n, tab, kind, outdir, mono, cap, smax, down, cap_step)

main()
