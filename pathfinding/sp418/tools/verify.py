#!/usr/bin/env python3
"""SP418: verify a circuit file against the DEFINITION of its target (not the table in the file).
Usage: verify.py FILE SPEC     SPEC: sum:N | thr:N:T | mod3:N:R
Evaluates the gates on every input row by plain interpretation; op is a 4-bit truth table, bit
2*va+vb. Prints the number of gates reachable from the outputs. Self-contained."""
import sys
tok = open(sys.argv[1]).read().split()
n, m, k = map(int, tok[:3]); nums = list(map(int, tok[3 + m:]))
gates = [tuple(nums[3 * i:3 * i + 3]) for i in range(k)]; outs = nums[3 * k:3 * k + m]
assert len(nums) == 3 * k + m
spec = sys.argv[2].split(":")
N = int(spec[1]); assert N == n
wt = lambda r: bin(r).count("1")
if spec[0] == "sum": want = lambda r: [(wt(r) >> j) & 1 for j in range(n.bit_length())]
elif spec[0] == "thr": want = lambda r: [1 if wt(r) >= int(spec[2]) else 0]
elif spec[0] == "mod3": want = lambda r: [1 if wt(r) % 3 == int(spec[2]) else 0]
else: raise SystemExit("bad spec")
assert m == len(want(0))
used, stack = set(), [o for o in outs if o >= n]
while stack:
    x = stack.pop()
    if x in used: continue
    used.add(x); stack += [y for y in gates[x - n][:2] if y >= n]
for r in range(1 << n):
    v = [(r >> i) & 1 for i in range(n)]
    for i, (a, b, op) in enumerate(gates):
        assert 0 <= a < n + i and 0 <= b < n + i and 0 <= op < 16
        v.append((op >> (2 * v[a] + v[b])) & 1)
    assert [v[o] for o in outs] == want(r), f"WRONG at row {r}"
print(f"{sys.argv[1]}: computes {sys.argv[2]} on all {1 << n} inputs with {len(used)} gates (two-input, full binary basis)")
