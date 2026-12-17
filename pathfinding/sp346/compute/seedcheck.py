"""Check that GHKK's 11-gate g1st circuit, normalized as in (a) and ordered as in (d), satisfies the
b2exact encoding at s = 11 (unit assumptions, one solver call)."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from b2exact import encode, table_bits, evaluate
from pysat.solvers import Solver

n = 5
f = table_bits(n, "166e7ac0")
XOR, OR, AND = [0, 1, 1, 0], [0, 1, 1, 1], [0, 0, 0, 1]
ANDN2 = [0, 0, 1, 0]  # a and not b
ANDN1 = [0, 1, 0, 0]  # not a and b
x0, x1, x2, x3, x4 = range(5)
# wires 5..15 = g1..g11
c = [(1, 2, XOR), (2, 3, XOR), (0, 2, XOR), (1, 4, XOR), (6, 8, OR), (3, 4, OR), (3, 8, AND),
     (5, 11, ANDN2), (7, 10, ANDN1), (9, 13, ANDN2), (12, 14, XOR)]
c = [(a, b, list(o)) for a, b, o in c]
assert all(evaluate(n, c, t) == f[t] for t in range(32))


def flip_reader(op, pos):
    # op index 2p+q; negate argument pos (0 = left, 1 = right)
    return [op[(2 * (p ^ (pos == 0)) + (q ^ (pos == 1)))] for p in (0, 1) for q in (0, 1)]


for g in range(len(c) - 1):
    a, b, o = c[g]
    if o[0] == 1:
        c[g] = (a, b, [1 - v for v in o])
        w = n + g
        for h in range(g + 1, len(c)):
            a2, b2, o2 = c[h]
            if a2 == w:
                o2 = flip_reader(o2, 0)
            if b2 == w:
                o2 = flip_reader(o2, 1)
            c[h] = (a2, b2, o2)
assert all(evaluate(n, c, t) == f[t] for t in range(32))


def swap(c, g):
    w1, w2 = n + g, n + g + 1
    m = {w1: w2, w2: w1}
    c[g], c[g + 1] = c[g + 1], c[g]
    for h in range(len(c)):
        a, b, o = c[h]
        a, b = m.get(a, a), m.get(b, b)
        if a > b:
            a, b = b, a
            o = [o[0], o[2], o[1], o[3]]
        c[h] = (a, b, o)


changed = True
while changed:
    changed = False
    for g in range(len(c) - 2):
        (a, b, _), (cc, d, _) = c[g], c[g + 1]
        if n + g not in (cc, d) and (cc, d) < (a, b):
            swap(c, g)
            changed = True
assert all(evaluate(n, c, t) == f[t] for t in range(32))
pool, cl, pairs = encode(n, f, 11)
assum = []
for g, (a, b, o) in enumerate(c):
    assum.append(pool.id(("s", n + g, a, b)))
    assum += [pool.id(("o", n + g, i)) if o[i] else -pool.id(("o", n + g, i)) for i in range(4)]
with Solver(name="cadical195", bootstrap_with=cl) as S:
    print("GHKK circuit (normalized, ordered) satisfies the s=11 encoding:", S.solve(assumptions=assum))
