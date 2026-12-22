#!/usr/bin/env python3
"""SP418: seed circuits over the full binary basis and an independent checker. Self-contained.
  mkseed.py sum N OUT      SUM_N from full adders (5 gates) and half adders (2 gates)
  mkseed.py check FILE     re-evaluate a circuit file on all rows; prints its size
File format: see b2cgp.c. op is a 4-bit truth table, bit 2*va+vb.
"""
import sys
XOR, AND = 0b0110, 0b1000

def sum_circuit(n):
    gates = []
    def g(a, b, op):
        gates.append((a, b, op)); return n + len(gates) - 1
    cols = {0: list(range(n))}
    outs = []
    w = 0
    while w in cols:
        c = cols[w]
        while len(c) > 1:
            if len(c) >= 3:
                a, b, d = c.pop(0), c.pop(0), c.pop(0)
                t = g(a, b, XOR); s = g(t, d, XOR); u = g(b, d, XOR); v = g(t, u, AND); cy = g(v, b, XOR)
            else:
                a, b = c.pop(0), c.pop(0)
                s = g(a, b, XOR); cy = g(a, b, AND)
            c.append(s); cols.setdefault(w + 1, []).append(cy)
        outs.append(c[0]); w += 1
    return gates, outs

def tables(n, m, f):
    return ["".join(str(f(r) >> j & 1) for r in range(1 << n)) for j in range(m)]

def write(path, n, tabs, gates, outs):
    with open(path, "w") as fh:
        fh.write(f"{n} {len(tabs)} {len(gates)}\n")
        for t in tabs: fh.write(t + "\n")
        for a, b, op in gates: fh.write(f"{a} {b} {op}\n")
        fh.write(" ".join(map(str, outs)) + "\n")

def check(path):
    tok = open(path).read().split()
    n, m, k = map(int, tok[:3]); tabs = tok[3:3 + m]
    nums = list(map(int, tok[3 + m:]))
    gates = [tuple(nums[3 * i:3 * i + 3]) for i in range(k)]; outs = nums[3 * k:3 * k + m]
    assert len(outs) == m and all(len(t) == 1 << n for t in tabs)
    used = set()
    stack = [o for o in outs if o >= n]
    while stack:
        x = stack.pop()
        if x in used: continue
        used.add(x)
        for y in gates[x - n][:2]:
            if y >= n: stack.append(y)
    for r in range(1 << n):
        v = [(r >> i) & 1 for i in range(n)]
        for i, (a, b, op) in enumerate(gates):
            assert a < n + i and b < n + i
            v.append((op >> (2 * v[a] + v[b])) & 1)
        for j in range(m):
            assert v[outs[j]] == int(tabs[j][r]), f"wrong at row {r} output {j}"
    print(f"{path}: n={n} outputs={m} gates listed={k} gates used={len(used)} CORRECT on all {1 << n} rows")

if sys.argv[1] == "sum":
    n = int(sys.argv[2]); m = n.bit_length()
    gates, outs = sum_circuit(n)
    assert len(outs) == m
    write(sys.argv[3], n, tables(n, m, lambda r: bin(r).count("1")), gates, outs)
    check(sys.argv[3])
elif sys.argv[1] == "check":
    check(sys.argv[2])
