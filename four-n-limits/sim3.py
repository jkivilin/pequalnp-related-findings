"""Candidate states that are tight for EVERY degree-weight function: each move must delete at most 4 and the weights
removed must exceed the weights added by at most one parameter (see sim.evaluate).  Uses sim.py."""
import copy, sys
from sim import St, evaluate
AND = (0, 0, 0, 1); XOR = (0, 1, 1, 0)
def build3(N):
    s = St()
    for i in range(N):
        j = (i + 1) % N
        s.params |= {f'x{i}', f'y{i}', f'T{i}', f'z{i}'}; s.aux |= {f'a{i}', f'b{i}', f'c{i}', f'd{i}'}
        s.eqs[f'E1_{i}'] = (frozenset({f'a{i}', f'x{i}', f'y{j}'}), 0)
        s.eqs[f'E2_{i}'] = (frozenset({f'b{i}', f'x{i}', f'T{j}'}), 0)
        s.eqs[f'E3_{i}'] = (frozenset({f'c{i}', f'y{i}', f'z{i}'}), 0)
        s.eqs[f'E4_{i}'] = (frozenset({f'd{i}', f'z{i}', f'z{j}'}), 0)
        s.gates[f'G{i}'] = (AND, ('v', f'x{i}'), ('v', f'y{i}'))
        s.gates[f'H{i}'] = (XOR, ('v', f'G{i}'), ('v', f'T{i}'))
        s.gates[f'A{i}'] = (AND, ('v', f'a{i}'), ('v', f'b{i}'))
        s.gates[f'B{i}'] = (XOR, ('v', f'A{i}'), ('v', f'H{i}'))
        s.gates[f'K{i}'] = (XOR, ('v', f'c{i}'), ('v', f'B{i}'))
        s.gates[f'C{i}'] = (XOR, ('v', f'H{i}'), ('v', f'd{i}'))
        s.gates[f'M{i}'] = (XOR, ('v', f'K{i}'), ('v', f'C{i}'))
    prev = 'M0'
    for i in range(1, N):
        s.gates[f'O{i}'] = (XOR, ('v', prev), ('v', f'M{i}')); prev = f'O{i}'
    s.out = (prev, 0)
    return s
def check(s0, label, show=6):
    t = copy.deepcopy(s0); t.normalize()
    norm = t.size() == s0.size() and t.params == s0.params
    form = s0.solved(); stats = {}; bad = []
    def run(name, kind, f):
        st = copy.deepcopy(s0); f(st); st.normalize()
        k, c, ok = evaluate(s0, st)
        key = (kind, k, tuple(v for d, v in sorted(c.items()))); stats[key] = stats.get(key, 0) + 1
        if not ok: bad.append((name, k, c))
    for x in sorted(s0.params):
        for c in (0, 1):
            run(f'{x}:={c}', 'fix parameter ' + x[0], lambda st, x=x, c=c: (st.params.discard(x), st.subst(x, ('c', c))))
    for v in sorted(s0.aux):
        for x in sorted(form[v]):
            for c in (0, 1):
                run(f'{v}:={c} (exchanged with {x})', 'fix auxiliary ' + v[0],
                    lambda st, v=v, x=x, c=c: (st.params.discard(x), st.aux.add(x), st.aux.discard(v), st.subst(v, ('c', c))))
    ps = sorted(s0.params)
    for i, x in enumerate(ps):
        for y in ps[i + 1:]:
            for c in (0, 1):
                run(f'{x}:={y}+{c}', 'identify two parameters', lambda st, x=x, y=y, c=c: (st.params.discard(x), st.subst(x, ('l', y, c))))
    degs = sorted(set(s0.deg(x) for x in s0.params))
    print(f'{label}: normalized {norm}; {len(s0.params)} parameters (degrees {degs}), {s0.size()} gates and equations ({s0.size()/len(s0.params):.2f} per parameter)')
    for (kind, k, c), cnt in sorted(stats.items()):
        if k >= 3 or kind.startswith('fix'): print(f'   {kind}: {cnt} moves delete {k}; degree classes (1, 2, 3+) change by {c}')
    print(f'   moves: {sum(stats.values())}; moves that pay more than 4 + max(w) for some weights: {len(bad)}', bad[:show])
    return bad
if __name__ == '__main__':
    check(build3(int(sys.argv[1]) if len(sys.argv) > 1 else 6), 'design 3')

def build4(N):
    """as build3, but no AND gate with auxiliary inputs: every auxiliary variable feeds one XOR gate above H"""
    s = St()
    for i in range(N):
        j = (i + 1) % N
        s.params |= {f'x{i}', f'y{i}', f'T{i}', f'z{i}'}; s.aux |= {f'a{i}', f'b{i}', f'c{i}', f'd{i}'}
        s.eqs[f'E1_{i}'] = (frozenset({f'a{i}', f'x{i}', f'y{j}'}), 0)
        s.eqs[f'E2_{i}'] = (frozenset({f'b{i}', f'x{i}', f'T{j}'}), 0)
        s.eqs[f'E3_{i}'] = (frozenset({f'c{i}', f'y{i}', f'z{i}'}), 0)
        s.eqs[f'E4_{i}'] = (frozenset({f'd{i}', f'z{i}', f'z{j}'}), 0)
        s.gates[f'G{i}'] = (AND, ('v', f'x{i}'), ('v', f'y{i}'))
        s.gates[f'H{i}'] = (XOR, ('v', f'G{i}'), ('v', f'T{i}'))
        s.gates[f'B{i}'] = (XOR, ('v', f'H{i}'), ('v', f'a{i}'))
        s.gates[f'C{i}'] = (XOR, ('v', f'H{i}'), ('v', f'b{i}'))
        s.gates[f'K{i}'] = (XOR, ('v', f'B{i}'), ('v', f'c{i}'))
        s.gates[f'M{i}'] = (XOR, ('v', f'C{i}'), ('v', f'd{i}'))
        s.gates[f'Q{i}'] = (AND, ('v', f'K{i}'), ('v', f'M{i}'))
    prev = 'Q0'
    for i in range(1, N):
        s.gates[f'O{i}'] = (XOR, ('v', prev), ('v', f'Q{i}')); prev = f'O{i}'
    s.out = (prev, 0)
    return s
