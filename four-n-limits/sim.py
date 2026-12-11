"""A small simulator of Mishra-Santhanam states, to check the bottleneck claim on an explicit state.

State: parameters, auxiliary variables, three-term equations over F2 (a set of variables and a constant), gates of
the acyclic part (a truth table on two inputs, each input a variable, a gate or a constant), an output.
Moves (each costs one unit of a): fix a parameter to a constant; fix an auxiliary variable to a constant after
exchanging it with a parameter it depends on (AR); identify the two parameter inputs of an AND gate (x := y + c).
After a move the deletions D1-D4 are applied until none applies.  For each move the script reports the number of
deleted gates and equations and the change of the multiset of parameter degrees, and checks that the move pays at
most 4 + max(w) for EVERY weight function w of the degree (classes 1, 2, 3+): at most 4 deletions, and the weights
removed minus weights added have negative mass at most one parameter.
This is my own model of the paper's operations, written from the paper's text; it is a check of one state, not of
the paper."""
import copy, itertools, sys

class St:
    def __init__(s):
        s.params = set(); s.aux = set(); s.eqs = {}; s.gates = {}; s.out = None
    def children(s, v):
        return [('e', n) for n, (vs, c) in s.eqs.items() if v in vs] + \
               [('g', n) for n, (tt, a, b) in s.gates.items() if a == ('v', v) or b == ('v', v)]
    def deg(s, v): return len(s.children(v))
    def is_paired(s, x): return False
    def size(s): return len(s.eqs) + len(s.gates)
    def subst(s, v, lit):
        """replace the variable or gate v by lit = ('c', bit) or ('l', u, neg)"""
        for n, (vs, c) in list(s.eqs.items()):
            if v in vs:
                vs = set(vs); vs.discard(v)
                if lit[0] == 'c': c ^= lit[1]
                else:
                    c ^= lit[2]
                    if lit[1] in vs: vs.discard(lit[1])
                    else: vs.add(lit[1])
                s.eqs[n] = (frozenset(vs), c)
        for n, (tt, a, b) in list(s.gates.items()):
            def rep(inp, pos, tt):
                if inp != ('v', v): return inp, tt
                if lit[0] == 'c': return ('c', lit[1]), tt
                if lit[2]:   # negate that input in the truth table
                    tt = tuple(tt[(i ^ (2 if pos == 0 else 1))] for i in range(4))
                return ('v', lit[1]), tt
            a2, tt = rep(a, 0, tt); b2, tt = rep(b, 1, tt)
            s.gates[n] = (tt, a2, b2)
        if s.out is not None and s.out[0] == v:
            s.out = ('const', lit[1] ^ s.out[1]) if lit[0] == 'c' else (lit[1], s.out[1] ^ lit[2])
    def normalize(s):
        changed = True
        while changed:
            changed = False
            for n, (vs, c) in list(s.eqs.items()):
                if len(vs) <= 2:
                    auxs = sorted(v for v in vs if v in s.aux)
                    if len(vs) == 0: del s.eqs[n]; changed = True; break
                    assert auxs, f'equation {n} lost its auxiliary variables: {vs}'
                    v = auxs[0]; rest = [u for u in vs if u != v]
                    del s.eqs[n]; s.aux.discard(v)
                    s.subst(v, ('c', c) if not rest else ('l', rest[0], c)); changed = True; break
            if changed: continue
            for n, (tt, a, b) in list(s.gates.items()):
                # value of the gate as a function of its non-constant inputs
                f = lambda x, y: tt[2 * x + y]
                A = [a[1]] if a[0] == 'c' else [0, 1]; B = [b[1]] if b[0] == 'c' else [0, 1]
                same = a[0] == 'v' and b[0] == 'v' and a[1] == b[1]
                pts = [(x, y) for x in A for y in B if not same or x == y]
                vals = {p: f(*p) for p in pts}
                res = None
                if len(set(vals.values())) == 1: res = ('c', next(iter(vals.values())))
                elif a[0] == 'v' and all(vals[p] == vals[q] for p in pts for q in pts if p[0] == q[0]):
                    res = ('l', a[1], vals[next(p for p in pts if p[0] == 0)])
                elif b[0] == 'v' and all(vals[p] == vals[q] for p in pts for q in pts if p[1] == q[1]):
                    res = ('l', b[1], vals[next(p for p in pts if p[1] == 0)])
                if res is not None:
                    del s.gates[n]; s.subst(n, res); changed = True; break
                if s.out[0] != n and not s.children(n):
                    del s.gates[n]; changed = True; break
            if changed: continue
            for v in sorted(s.aux):          # an auxiliary variable used in one equation only
                ch = s.children(v)
                if len(ch) == 1 and ch[0][0] == 'e' and s.out[0] != v:
                    del s.eqs[ch[0][1]]; s.aux.discard(v); changed = True; break
            if changed: continue
            for x in sorted(s.params):       # D4: an unpaired isolated parameter whose child is an equation
                if s.is_paired(x): continue
                ch = s.children(x)
                if len(ch) == 1 and ch[0][0] == 'e':
                    vs, c = s.eqs[ch[0][1]]; q = sorted(v for v in vs if v in s.aux)
                    if q:
                        del s.eqs[ch[0][1]]; s.params.discard(x); s.aux.discard(q[0]); s.params.add(q[0]); changed = True; break
    def solved(s):
        """each auxiliary variable as a set of parameters (its linear part), by elimination"""
        rows = [set(vs) for vs, c in s.eqs.values()]; form = {}
        aux = sorted(s.aux); piv = {}
        for v in aux:
            r = next((r for r in rows if v in r and id(r) not in piv.values()), None)
            assert r is not None, 'singular'
            piv[v] = id(r)
            for r2 in rows:
                if r2 is not r and v in r2: r2 ^= r
        for v in aux:
            r = next(r for r in rows if id(r) == piv[v]); form[v] = {u for u in r if u != v}
            assert form[v] <= s.params
        return form

def cls(d): return min(d, 3)
def profile(s): return sorted((x, cls(s.deg(x))) for x in s.params)
def evaluate(before, after):
    k = before.size() - after.size()
    c = {1: 0, 2: 0, 3: 0}
    for x in before.params:
        if before.deg(x): c[cls(before.deg(x))] -= 1
    for x in after.params:
        if after.deg(x): c[cls(after.deg(x))] += 1
    negmass = -sum(v for v in c.values() if v < 0)
    return k, c, (k <= 4 and negmass <= 1)

def build(N):
    s = St()
    for i in range(N):
        j = (i + 1) % N
        s.params |= {f'x{i}', f'y{i}', f'T{i}'}; s.aux |= {f'p{i}', f'r{i}', f's{i}'}
        s.eqs[f'E1_{i}'] = (frozenset({f'p{i}', f'x{i}', f'y{j}'}), 0)
        s.eqs[f'E2_{i}'] = (frozenset({f'r{i}', f'x{i}', f'T{j}'}), 0)
        s.eqs[f'E3_{i}'] = (frozenset({f's{i}', f'y{i}', f'p{j}'}), 0)
        AND = (0, 0, 0, 1); XOR = (0, 1, 1, 0)
        s.gates[f'G{i}'] = (AND, ('v', f'x{i}'), ('v', f'y{i}'))
        s.gates[f'H{i}'] = (XOR, ('v', f'G{i}'), ('v', f'T{i}'))
        s.gates[f'A{i}'] = (AND, ('v', f'r{i}'), ('v', f's{i}'))
        s.gates[f'B{i}'] = (XOR, ('v', f'H{i}'), ('v', f'A{i}'))
    for i in range(N):
        s.gates[f'C{i}'] = (XOR, ('v', f'H{i}'), ('v', f'B{(i + 1) % N}'))
    prev = 'C0'
    for i in range(1, N):
        s.gates[f'O{i}'] = (XOR, ('v', prev), ('v', f'C{i}')); prev = f'O{i}'
    s.out = (prev, 0)
    return s

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    s0 = build(N); t = copy.deepcopy(s0); t.normalize()
    assert t.size() == s0.size() and t.params == s0.params, 'the state is not normalized'
    form = s0.solved()
    print(f'N = {N}: {len(s0.params)} parameters, {len(s0.aux)} auxiliary variables, {len(s0.eqs)} equations, {len(s0.gates)} gates;'
          f' parameter degrees {sorted(set(s0.deg(x) for x in s0.params))}')
    worst = {}; bad = []
    def run(name, kind, f):
        st = copy.deepcopy(s0); f(st); st.normalize()
        k, c, ok = evaluate(s0, st)
        key = (kind, k, tuple(sorted(c.items())))
        worst[key] = worst.get(key, 0) + 1
        if not ok: bad.append((name, k, c))
    for x in sorted(s0.params):
        for c in (0, 1):
            def f(st, x=x, c=c): st.params.discard(x); st.subst(x, ('c', c))
            run(f'{x}:={c}', 'fix a parameter ' + x[0], f)
    for v in sorted(s0.aux):
        for x in sorted(form[v]):
            for c in (0, 1):
                def f(st, v=v, x=x, c=c):
                    st.params.discard(x); st.aux.add(x); st.aux.discard(v)      # AR: v becomes a parameter, then is fixed
                    st.subst(v, ('c', c))
                run(f'{v}:={c} (exchanged with {x})', 'fix an auxiliary variable ' + v[0], f)
    for i in range(N):
        for c in (0, 1):
            def f(st, i=i, c=c): st.params.discard(f'x{i}'); st.subst(f'x{i}', ('l', f'y{i}', c))
            run(f'x{i}:=y{i}+{c}', 'identify the inputs of G', f)
    for key, cnt in sorted(worst.items()):
        kind, k, c = key
        print(f'  {kind}: {cnt} moves delete {k} gates/equations; parameter weights change by ' +
              ', '.join(f'{v:+d}*w{d}' for d, v in c if v))
    print(f'moves checked: {sum(worst.values())}; moves that could pay more than 4 + max(w): {len(bad)}')
    for b in bad[:10]: print('   ', b)
