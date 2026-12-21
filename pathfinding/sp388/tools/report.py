"""Join and check the exact depth profiles of 4-input functions.
Usage: report.py DSAT.jsonl DEPTH2.npy ENUM3.json JOIN386.json OUT.json
Checks: every stored circuit re-evaluated (value, depth <= D, gate count); SAT at D = 2 against the
shortest-path table for all 65,534 functions; SAT against the 3-gate enumeration; monotonicity in D;
size(D) >= ... relations with A (AND/OR gates, fan-in 2, NOT free) and C (NOT counted) of project 386.
Prints the report and ALL OK or the failures. Self-contained (needs numpy).
"""
import collections
import itertools
import json
import sys

import numpy as np

FULL = 0xFFFF
ROWS = range(16)
LIT = []
for i in range(4):
    p = sum(1 << r for r in ROWS if r >> i & 1)
    LIT += [p, FULL ^ p]
PERMS = list(itertools.permutations(range(4)))


def permute(t, p):
    out = 0
    for r in ROWS:
        if t >> r & 1:
            out |= 1 << sum(((r >> i) & 1) << p[i] for i in range(4))
    return out


def negin(t, i):
    out = 0
    for r in ROWS:
        if t >> r & 1:
            out |= 1 << (r ^ (1 << i))
    return out


def orbit(t):
    o = set()
    for mask in range(16):
        u = t
        for i in range(4):
            if mask >> i & 1:
                u = negin(u, i)
        for v in (u, FULL ^ u):
            for p in PERMS:
                o.add(permute(v, p))
    return o


def evaluate(gates):
    vals, depth = list(LIT), [0] * 8
    for typ, ins in gates:
        v = FULL if typ == "and" else 0
        for w in ins:
            v = (v & vals[w]) if typ == "and" else (v | vals[w])
        vals.append(v)
        depth.append(1 + max((depth[w] for w in ins), default=0))
    return (vals[-1], depth[-1]) if gates else (None, 0)


def main():
    recs = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
    d2 = np.load(sys.argv[2])
    en = json.load(open(sys.argv[3]))
    j386 = json.load(open(sys.argv[4]))
    fails = []
    depths = sorted({r["D"] for r in recs})
    S = {}
    for r in recs:
        if r["size"] > 0:
            v, d = evaluate(r["gates"])
            if v != r["rep"] or d > r["D"] or len(r["gates"]) != r["size"]:
                fails.append(("circuit", r["rep"], r["D"]))
        S[(r["rep"], r["D"])] = r["size"]
    reps = sorted({r["rep"] for r in recs})
    rep_of = {}
    for t in reps:
        for u in orbit(t):
            rep_of[u] = t
    if len(rep_of) != 65534:
        fails.append(("orbits cover", len(rep_of)))
    missing = [(hex(t), D) for t in reps for D in depths if (t, D) not in S]
    print(f"NPN classes {len(reps)}; depths {depths}; missing (class, depth): {missing}")
    # depth 2 against the shortest-path table, all functions
    bad = sum(1 for f in range(1, FULL) if (rep_of[f], 2) in S and S[(rep_of[f], 2)] != d2[f])
    print(f"depth 2: SAT value of the class against the shortest-path value of each function: {bad} differences over 65534")
    if bad:
        fails.append(("depth2", bad))
    # enumeration of <= 3 gates
    cmp_n = cmp_bad = 0
    for (t, D), s in S.items():
        e = en.get(str(t), {}).get(str(min(D, 3)))
        cmp_n += 1
        if (s <= 3) != (e is not None) or (e is not None and e != s):
            cmp_bad += 1
    print(f"enumeration of all circuits with <= 3 gates: {cmp_n} (class, depth) pairs compared, {cmp_bad} disagree")
    if cmp_bad:
        fails.append(("enum3", cmp_bad))
    # monotone in D
    mono = sum(1 for t in reps for a, b in zip(depths, depths[1:]) if (t, a) in S and (t, b) in S and S[(t, b)] > S[(t, a)])
    print(f"size non-increasing in the depth limit: {mono} violations")
    if mono:
        fails.append(("monotone", mono))
    T = range(1, FULL)
    for D in depths:
        ok = [f for f in T if (rep_of[f], D) in S]
        h = collections.Counter(S[(rep_of[f], D)] for f in ok)
        hc = collections.Counter(S[(t, D)] for t in reps if (t, D) in S)
        print(f"depth <= {D}: functions per size {sorted(h.items())}; classes per size {sorted(hc.items())}")
    last = depths[-1]
    for a, b in zip(depths, depths[1:]):
        ch = [t for t in reps if (t, a) in S and (t, b) in S and S[(t, a)] != S[(t, b)]]
        print(f"classes whose size changes from depth {a} to {b}: {len(ch)}" + (": " + ", ".join(f"0x{t:04x} {S[(t, a)]}->{S[(t, b)]}" for t in ch) if ch else ""))
    # relation to A and C
    A = {int(k): v["andor"] for k, v in j386.items()}
    C = {int(k): v["circuit"] for k, v in j386.items()}
    L = {int(k): v["leaves"] for k, v in j386.items()}
    for D in depths:
        pairs = [(S[(rep_of[f], D)], A[f], C[f], L[f]) for f in T if (rep_of[f], D) in S]
        gtA = sum(1 for s, a, c, l in pairs if s > a)
        eqA = sum(1 for s, a, c, l in pairs if s == a)
        ltA = sum(1 for s, a, c, l in pairs if s < a)
        mx = max(s - a for s, a, c, l in pairs)
        mn = min(s - a for s, a, c, l in pairs)
        gtL = sum(1 for s, a, c, l in pairs if s > l - 1 and l > 1)
        print(f"depth <= {D} against A (fan-in 2, NOT free): smaller {ltA}, equal {eqA}, larger {gtA}; difference from {mn} to {mx}; larger than the formula gate count L - 1: {gtL}")
    names = {0x6996: "parity", 0x1669: "A=10 class 0x1669", 0x166b: "A=10 class 0x166b", 0x1681: "A=10 class 0x1681",
             0x1683: "A=10 class 0x1683", 0xe8e8: "majority of 3", 0xfee8: "threshold >= 2 of 4", 0xe880: "threshold >= 3 of 4",
             0x1668: "exactly 2 of 4", 0x0116: "exactly 1 of 4", 0x9696: "XOR of 3", 0x6666: "XOR of 2", 0xe4e4: "2:1 multiplexer",
             0x8421: "equality of two 2-bit numbers", 0x7888: "ab XOR cd"}
    print("named functions: size at each depth limit; A; C; leaves")
    for t, nm in names.items():
        row = [S.get((rep_of[t], D), "?") for D in depths]
        print(f"   {nm:32s} 0x{t:04x}: {row}  A {A[t]}  C {C[t]}  L {L[t]}")
    for D in depths:
        vals = {t: S[(t, D)] for t in reps if (t, D) in S}
        m = max(vals.values())
        print(f"hardest classes at depth <= {D} (size {m}): " + ", ".join(f"0x{t:04x}" for t in vals if vals[t] == m))
    out = {str(f): {str(D): S[(rep_of[f], D)] for D in depths if (rep_of[f], D) in S} for f in T}
    json.dump(out, open(sys.argv[5], "w"))
    print("\n" + ("ALL OK" if not fails and not missing else ("INCOMPLETE" if not fails else "FAILED: " + repr(fails[:5]))))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
