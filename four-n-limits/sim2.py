"""Search by hand-designed candidates for a 'tight' state under the paper's flat weights: every single move deletes
at most 4 gates/equations and removes no parameter other than the fixed one.  Uses sim.py."""
import copy, sys
from sim import St, evaluate
AND = (0, 0, 0, 1); XOR = (0, 1, 1, 0)
def build2(N):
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
    prev = 'K0'
    for i in range(1, N):
        s.gates[f'O{i}'] = (XOR, ('v', prev), ('v', f'K{i}')); prev = f'O{i}'
    s.out = (prev, 0)
    return s
def check(s0, label):
    t = copy.deepcopy(s0); t.normalize()
    norm = t.size() == s0.size() and t.params == s0.params
    form = s0.solved(); stats = {}; bad = []
    def run(name, kind, f):
        st = copy.deepcopy(s0); f(st); st.normalize()
        k, c, _ = evaluate(s0, st); lost = -sum(c.values())
        stats[(kind, k, lost)] = stats.get((kind, k, lost), 0) + 1
        if k > 4 or lost > 1: bad.append((name, k, lost))
    for x in sorted(s0.params):
        for c in (0, 1):
            def f(st, x=x, c=c): st.params.discard(x); st.subst(x, ('c', c))
            run(f'{x}:={c}', 'fix parameter ' + x[0], f)
    for v in sorted(s0.aux):
        for x in sorted(form[v]):
            for c in (0, 1):
                def f(st, v=v, x=x, c=c):
                    st.params.discard(x); st.aux.add(x); st.aux.discard(v); st.subst(v, ('c', c))
                run(f'{v}:={c} (exchanged with {x})', 'fix auxiliary ' + v[0], f)
    ps = sorted(s0.params)
    for i, x in enumerate(ps):
        for y in ps[i + 1:]:
            for c in (0, 1):
                def f(st, x=x, y=y, c=c): st.params.discard(x); st.subst(x, ('l', y, c))
                run(f'{x}:={y}+{c}', 'identify two parameters', f)
    print(f'{label}: normalized {norm}; {len(s0.params)} parameters, {s0.size()} gates and equations ({s0.size()/len(s0.params):.2f} per parameter)')
    for (kind, k, lost), cnt in sorted(stats.items()):
        print(f'   {kind}: {cnt} moves delete {k}, parameters no longer used: {lost}')
    print(f'   moves: {sum(stats.values())}; moves better than "4 deletions, one parameter": {len(bad)}', bad[:6])
    return bad
if __name__ == '__main__':
    check(build2(int(sys.argv[1]) if len(sys.argv) > 1 else 6), 'design 2')
