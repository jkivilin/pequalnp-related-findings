#!/usr/bin/env python3
"""SP464 E2: job list of 6-input block compositions as hex truth tables (bit t = value on input with x_(i+1) = bit i of t)."""
F3 = {'AND3': lambda a, b, c: a & b & c, 'OR3': lambda a, b, c: a | b | c, 'MAJ3': lambda a, b, c: (a & b) | (a & c) | (b & c),
      'XOR3': lambda a, b, c: a ^ b ^ c, 'MUX': lambda a, b, c: b if a else c, 'EX1': lambda a, b, c: int(a + b + c == 1)}
F2 = {'AND2': lambda a, b: a & b, 'OR2': lambda a, b: a | b, 'XOR2': lambda a, b: a ^ b}
def tt(fn, n): return sum(fn(*[(t >> i) & 1 for i in range(n)]) << t for t in range(1 << n))
for fn, f in F3.items():
    for gn, g in F2.items():
        print('%s_o_%s 6 %x' % (fn, gn, tt(lambda a, b, c, d, e, h: f(g(a, b), g(c, d), g(e, h)), 6)))
for fn, f in F2.items():
    for gn, g in F3.items():
        print('%s_o_%s 6 %x' % (fn, gn, tt(lambda a, b, c, d, e, h: f(g(a, b, c), g(d, e, h)), 6)))
