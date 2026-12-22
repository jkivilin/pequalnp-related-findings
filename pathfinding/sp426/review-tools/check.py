"""Independent checks: (a) re-evaluate a SAT witness from its input NAMES on all pairs/triples;
(b) brute-force: does any monotone circuit with <= 2 gates over model-r inputs compute h?"""
import json, re, sys
from itertools import combinations
def rows_of(n): return [frozenset(c) for c in combinations(range(n), 2)] + [frozenset(c) for c in combinations(range(n), 3)]
def h(q, S): return int(len(q & S) == 0) if len(q) == 2 else int(len(q & S) <= 1)
def inval(name, q):
    m = re.fullmatch(r"x(\d+)", name)
    if m: return int(int(m.group(1)) in q)
    m = re.fullmatch(r"Thr(\d+)\(x-\{([\d,]*)\}\)", name)
    R = set(int(v) for v in m.group(2).split(",") if v)
    return int(len(q - R) >= int(m.group(1)))
def witness(path, r):
    rec = json.load(open(path)); k, n = rec["k"], rec["n"]; S = set(range(k))
    used = set()
    for q in rows_of(n):
        vals = {}
        def get(x):
            if x.startswith("g") and x[1:].isdigit(): return vals[x]
            used.add(x); return inval(x, q)
        for gi, (a, b, op) in enumerate(rec["circuit"]):
            va, vb = get(a), get(b); vals[f"g{gi}"] = (va & vb) if op == "and" else (va | vb)
        assert vals[f"g{len(rec['circuit'])-1}"] == h(q, S), (path, q)
    for x in used:
        m = re.fullmatch(r"Thr(\d+)\(x-\{([\d,]*)\}\)", x)
        assert m is None or len([v for v in m.group(2).split(",") if v]) <= r
    print("witness OK", path, rec["circuit"])
def brute(k, n, r):
    S = set(range(k)); rows = rows_of(n)
    T = sum(h(q, S) << i for i, q in enumerate(rows))
    ins = set()
    for i in range(n): ins.add(sum(1 << t for t, q in enumerate(rows) if i in q))
    for sz in range(r + 1):
        for R in combinations(range(n), sz):
            for j in range(4):
                ins.add(sum(1 << t for t, q in enumerate(rows) if len(q - set(R)) >= j))
    ins = list(ins); full = (1 << len(rows)) - 1
    if T in ins: print(k, n, r, "size 0"); return
    up = [w for w in ins if w & T == T]; dn = [w for w in ins if w & ~T & full == 0]
    # size 1
    if any(a & b == T for a, b in combinations(up, 2)) or any(a | b == T for a, b in combinations(dn, 2)):
        print(k, n, r, "size 1 SAT"); return
    # size 2: out = c op1 (a op0 b); out >= T requires both args of an AND >= T, of an OR <= T
    g0 = set()
    for a, b in combinations(ins, 2): g0.add(a & b); g0.add(a | b)
    for g in g0:
        if g & T == T and any(c & g == T for c in up): print(k, n, r, "size 2 SAT"); return
        if g & ~T & full == 0 and any(c | g == T for c in dn): print(k, n, r, "size 2 SAT"); return
    print(k, n, r, f"no circuit with <= 2 gates (inputs {len(ins)}, up {len(up)}, down {len(dn)}, g0 {len(g0)})")
if __name__ == "__main__":
    if sys.argv[1] == "w": witness(sys.argv[2], int(sys.argv[3]))
    else: brute(*map(int, sys.argv[2:5]))
