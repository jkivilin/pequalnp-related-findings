"""Merge the run files of the 4-input AND/OR/NOT library, check everything, write the library.

Usage: merge_check.py OLD_LIB.json OUT_LIB.json RUN.jsonl [RUN.jsonl ...]
Classes with an exact size: circuit re-evaluated, gate count = size, all 24 input renamings re-evaluated.
Classes without one get a proven range: lower = max(refuted total + 1 from their own records, largest
neighbour lower bound - 1), iterated to a fixed point, upper = smallest neighbour upper bound + 1 with an explicit circuit built from
the neighbour's circuit (a NOT on the output, or a NOT on one input) and re-evaluated. Neighbours of f:
not f, and f with one input negated; the law |C(f) - C(neighbour)| <= 1 holds by that construction.
Output: {"<table>": {"size": s or null, "lower": l, "upper": u, "gates": [...]}} for all 65536 tables; the two
constants are {"size": null, "constant": true, ...} (not in the library; 2 gates as x AND NOT x).
Prints ALL OK or the failures. Self-contained.
"""
import collections
import itertools
import json
import sys

NI = 4
ROWS = range(16)
FULL = 0xFFFF
PROJ = [sum(1 << r for r in ROWS if r >> i & 1) for i in range(NI)]


def evaluate(gates):
    vals = list(PROJ)
    for k, (op, ins) in enumerate(gates):
        assert all(0 <= w < NI + k for w in ins), "gate reads a later wire"
        assert op in ("not", "and", "or") and len(ins) == (1 if op == "not" else 2)
        if op == "not":
            vals.append(FULL ^ vals[ins[0]])
        elif op == "and":
            vals.append(vals[ins[0]] & vals[ins[1]])
        else:
            vals.append(vals[ins[0]] | vals[ins[1]])
    return vals[-1]


def permute(t, p):
    out = 0
    for y in ROWS:
        x = sum((y >> p[i] & 1) << i for i in range(NI))
        out |= (t >> x & 1) << y
    return out


def negate_input(t, i):
    return sum((t >> (r ^ (1 << i)) & 1) << r for r in ROWS)


def with_output_not(gates, table_of_gates):
    """Circuit for the complement. Projections have no gates: NOT of the input."""
    if not gates:
        return [["not", [PROJ.index(table_of_gates)]]]
    return gates + [["not", [NI + len(gates) - 1]]]


def with_input_not(gates, i, table_of_gates):
    """Circuit for g(x with x_i negated), from a circuit for g: one NOT on x_i in front."""
    if not gates:                                   # g is a projection x_j
        j = PROJ.index(table_of_gates)
        return [["not", [i]]] if j == i else None   # x_j itself when j != i: handled by the caller
    def w(a):
        if a == i:
            return NI
        return a if a < NI else a + 1
    return [["not", [i]]] + [[op, [w(a) for a in ins]] for op, ins in gates]


def main():
    old, out, runs = sys.argv[1], sys.argv[2], sys.argv[3:]
    recs = [json.loads(l) for f in runs for l in open(f) if l.strip()]
    fails = []
    perms = list(itertools.permutations(range(NI)))
    exact, refuted, consts, solver = {}, collections.defaultdict(int), set(), collections.Counter()
    dup = 0
    for r in recs:
        t = r["rep"]
        if r.get("constant"):
            consts.add(t)
        elif r["size"] is None:
            refuted[t] = max(refuted[t], r["unknown"][0] - 1)   # all totals below the unknown one were refuted
        else:
            if t in exact:
                dup += 1
                if exact[t]["size"] != r["size"]:
                    fails.append(f"two runs disagree on {t}")
                continue
            exact[t] = r
            solver[r.get("solver", "cadical195")] += 1
    lib = {}
    for t in consts:
        # constants are outside the library: without constant inputs they need 2 gates (x AND NOT x)
        lib[t] = {"size": None, "constant": True, "lower": None, "upper": None, "gates": None}
    for t, r in exact.items():
        s, gates = r["size"], r["gates"]
        if len(gates) != s:
            fails.append(f"gate count {t}")
        if evaluate(gates) != t if gates else t not in PROJ:
            fails.append(f"evaluation {t}")
        for p in perms:
            u = permute(t, p)
            g = [[op, [p[a] if a < NI else a for a in ins]] for op, ins in gates]
            if (evaluate(g) if g else PROJ[p[PROJ.index(t)]]) != u:
                fails.append(f"permuted evaluation {t} {p}")
            lib.setdefault(u, {"size": s, "lower": s, "upper": s, "gates": g})
    open_tables = [t for t in range(1 << 16) if t not in lib]
    const_tables = {t for t, v in lib.items() if v.get("constant")}
    open_classes = {min(permute(t, p) for p in perms) for t in open_tables}
    own_lo = {t: max(refuted.get(permute(t, p), 0) for p in perms) + 1 for t in open_tables}
    changed = True
    while changed:                                  # ranges may come through neighbours that are open too
        changed = False
        for t in open_tables:
            cur = lib.get(t)
            lo = cur["lower"] if cur else own_lo[t]
            best = cur["gates"] if cur else None
            for kind, i, g in [("out", None, FULL ^ t)] + [("in", i, negate_input(t, i)) for i in range(NI)]:
                e = lib.get(g)
                if e is None or e.get("constant"):
                    continue
                lo = max(lo, e["lower"] - 1)
                c = with_output_not(e["gates"], g) if kind == "out" else with_input_not(e["gates"], i, g)
                if c is None:
                    continue
                if evaluate(c) != t:
                    fails.append(f"range circuit wrong for {t}")
                if best is None or len(c) < len(best):
                    best = c
            if best is not None and (cur is None or lo > cur["lower"] or len(best) < cur["upper"]):
                lib[t] = {"size": None, "lower": lo, "upper": len(best), "gates": best}
                changed = True
    for t in open_tables:
        if t not in lib:
            fails.append(f"no range for {t}")
    print(f"records {len(recs)} (duplicates of exact classes: {dup}); exact classes {len(exact)}, constants {len(consts)}, "
          f"open classes {len(open_classes)} ({len(open_tables)} tables); solvers {dict(solver)}")
    print("classes per exact size:", sorted(collections.Counter(r["size"] for r in exact.values()).items()))
    print("tables per exact size:", sorted(collections.Counter(v["size"] for v in lib.values() if v["size"] is not None).items()))
    print("open classes with ranges:", sorted((c, lib[c]["lower"], lib[c]["upper"]) for c in open_classes if c in lib))
    o = json.load(open(old))
    same = diff = skipped = 0
    for k, v in o.items():
        e = lib.get(int(k))
        if v["size"] is None or e is None or e["size"] is None or v["gates"] is None:
            skipped += 1
        elif e["size"] == v["size"]:
            same += 1
        else:
            diff += 1
            fails.append(f"old size differs at {k}: {v['size']} vs {e['size']}")
    print(f"old library ({len(o)} tables): {same} agree, {diff} differ, {skipped} not compared (constants or open)")
    bad1 = bad2 = 0
    for t in range(1 << 16):
        a = lib[t]
        for g in [FULL ^ t] + [negate_input(t, i) for i in range(NI)]:
            b = lib[g]
            if a["size"] is not None and b["size"] is not None and abs(a["size"] - b["size"]) > 1:
                if g == FULL ^ t:
                    bad1 += 1
                else:
                    bad2 += 1
    print(f"law |C(f) - C(not f)| <= 1 on exact pairs: {bad1} violations; input-negation law: {bad2} violations")
    if bad1 or bad2:
        fails.append("law violated")
    if any(v["lower"] > v["upper"] for v in lib.values() if not v.get("constant")):
        fails.append("empty range")
    secs = [r.get("seconds", 0) for r in exact.values()]
    slow = sorted(exact.values(), key=lambda r: -r.get("seconds", 0))[:5]
    print(f"core-hours of the kept exact records {sum(secs) / 3600:.1f}; slowest classes (rep, size, s, solver):",
          [(r["rep"], r["size"], r["seconds"], r.get("solver", "cadical195")) for r in slow])
    by = collections.defaultdict(list)
    for r in exact.values():
        by[r["size"]].append(r.get("seconds", 0))
    print("mean and max seconds per size:", {k: (round(sum(v) / len(v), 1), max(v)) for k, v in sorted(by.items())})
    json.dump({str(t): lib[t] for t in range(1 << 16)}, open(out, "w"))
    print("ALL OK" if not fails else "FAILED: " + "; ".join(fails[:10]))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
