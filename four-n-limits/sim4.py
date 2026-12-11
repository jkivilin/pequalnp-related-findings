"""Does the potential bound itself, as an invariant, exclude tight states?  No: put a heavy top on build2.
build2top(N, h): the bottom layer of build2 and, above the gates K_i, h extra layers of AND/XOR gates.  The state has
more than 4 gates per parameter (so V = s + 6 I >= 10 a, the bound a disperser state must satisfy), and every single
move still deletes at most 4.  Uses sim.py and sim3.check."""
import sys
from sim import St
from sim3 import check
AND = (0, 0, 0, 1); XOR = (0, 1, 1, 0)
def build2top(N, h):
    s = St()
    for i in range(N):
        j = (i + 1) % N
        s.params |= {f'x{i}', f'y{i}', f'T{i}'}; s.aux |= {f'a{i}', f'b{i}', f'c{i}'}
        s.eqs[f'E1_{i}'] = (frozenset({f'a{i}', f'x{i}', f'y{j}'}), 0)
        s.eqs[f'E2_{i}'] = (frozenset({f'b{i}', f'x{i}', f'T{j}'}), 0)
        s.eqs[f'E3_{i}'] = (frozenset({f'c{i}', f'y{i}', f'T{i}'}), 0)
        s.gates[f'G{i}'] = (AND, ('v', f'x{i}'), ('v', f'y{i}'))
        s.gates[f'H{i}'] = (XOR, ('v', f'G{i}'), ('v', f'T{i}'))
        s.gates[f'A{i}'] = (AND, ('v', f'a{i}'), ('v', f'b{i}'))
        s.gates[f'B{i}'] = (XOR, ('v', f'A{i}'), ('v', f'H{i}'))
        s.gates[f'K{i}'] = (XOR, ('v', f'c{i}'), ('v', f'B{i}'))
    prevlayer = [f'K{i}' for i in range(N)]
    for l in range(h):
        cur = []
        for i in range(N):
            u = f'U{l}_{i}'; v = f'V{l}_{i}'
            s.gates[u] = (AND, ('v', prevlayer[i]), ('v', prevlayer[(i + 1) % N]))
            s.gates[v] = (XOR, ('v', u), ('v', prevlayer[(i + 2) % N]))
            cur.append(v)
        prevlayer = cur
    prev = prevlayer[0]
    for i in range(1, N):
        s.gates[f'O{i}'] = (XOR, ('v', prev), ('v', prevlayer[i])); prev = f'O{i}'
    s.out = (prev, 0)
    return s
if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6; h = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    s0 = build2top(N, h)
    bad = check(s0, f'build2 with {h} top layers, N = {N}', show=3)
    m = len(s0.params); V = s0.size() + 6 * m
    print(f'   V = s + 6 I = {V}; 10 a = {10 * m}; V >= 10 a: {V >= 10 * m}; tight for flat weights (no move beyond 4 deletions / one parameter): {not any(k > 4 for _, k, _ in bad)}')
