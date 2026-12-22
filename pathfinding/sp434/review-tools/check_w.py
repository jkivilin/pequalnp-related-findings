"""Brute force over monotone circuits with <= 2 gates; rows = slices of weight w and/or w+1.
mode: glue | lo (weight w only) | hi (weight w+1 only)."""
import sys
from itertools import combinations
def rows_of(n, w, mode):
    ws = {"glue": [w, w + 1], "lo": [w], "hi": [w + 1]}[mode]
    return [frozenset(c) for d in ws for c in combinations(range(n), d)]
def h(q, S, w): return int(len(q & S) == 0) if len(q) == w else int(len(q & S) <= 1)
def inputs(n, r, w, rows):
    ins = {}
    for i in range(n): ins.setdefault(sum(1 << t for t, q in enumerate(rows) if i in q), f"x{i}")
    for sz in range(r + 1):
        for R in combinations(range(n), sz):
            for j in range(1, w + 3):
                ins.setdefault(sum(1 << t for t, q in enumerate(rows) if len(q - set(R)) >= j), f"Thr{j}(x-{set(R)})")
    return ins
def brute(k, n, r, w, mode):
    S = set(range(k)); rows = rows_of(n, w, mode)
    T = sum(h(q, S, w) << i for i, q in enumerate(rows))
    insd = inputs(n, r, w, rows); ins = list(insd); full = (1 << len(rows)) - 1
    tag = f"w={w} k={k} n={n} r={r} {mode}:"
    if T in insd: print(tag, "size 0", insd[T]); return 0
    up = [x for x in ins if x & T == T]; dn = [x for x in ins if x & ~T & full == 0]
    if any(a & b == T for a, b in combinations(up, 2)) or any(a | b == T for a, b in combinations(dn, 2)):
        print(tag, "size 1"); return 1
    g0 = set()
    for a, b in combinations(ins, 2): g0.add(a & b); g0.add(a | b)
    for g in g0:
        if g & T == T and any(c & g == T for c in up): print(tag, "size 2"); return 2
        if g & ~T & full == 0 and any(c | g == T for c in dn): print(tag, "size 2"); return 2
    print(tag, f"no circuit with <= 2 gates (inputs {len(ins)}, up {len(up)}, down {len(dn)}, g0 {len(g0)})"); return 3
def cover(k, n, r, w, blocks, mode="glue"):
    S = set(range(k)); rows = rows_of(n, w, mode)
    ok = all(h(q, S, w) == int(all(len(q - set(B)) >= w for B in blocks)) for q in rows)
    print(f"w={w} k={k} n={n} {mode} cover AND of {len(blocks)} Thr{w}(x-B): {'OK' if ok else 'FAIL'}")
def identities(n, w):
    ok = True
    for t in combinations(range(n), w + 1):
        t = set(t)
        for u in range(n):
            ok &= (len(t - {u}) >= w + 1) == (u not in t)
            for v in range(u + 1, n):
                ok &= (len(t - {u, v}) >= w) == (not (u in t and v in t))
                ok &= (len(t - {u, v}) >= w + 1) == (u not in t and v not in t)
    print(f"w={w} n={n} Q/R/V identities on (w+1)-sets:", ok)
if __name__ == "__main__":
    a = sys.argv
    if a[1] == "b": brute(int(a[2]), int(a[3]), int(a[4]), int(a[5]), a[6])
    elif a[1] == "i": identities(int(a[2]), int(a[3]))
