"""The simulator with pairs (Mishra-Santhanam's P), and a search for the best strategy under the paper's potential
V = s + 4 q + 6 * #(unpaired parameters of degree >= 1), with a = m - q (m counts all parameters, used or not).

Operations (my reading of the paper's section 2.4, each followed by the deletions D1-D4):
  UF   fix an unpaired parameter to 0 or 1; or exchange an auxiliary variable with an UNPAIRED parameter it depends on
       (AR) and fix it; or identify two unpaired parameters that share a child (x := y + c).        da = -1
  PC   pair two unpaired parameters x, y that are the two inputs of an AND-type gate, with the polarity that makes
       that gate constant on (x + al)(y + be) = 0.                                                 da = -1
  PF   for a pair: x := al, or y := be, or x := y + al + be + 1; the pair is removed.              da = 0
Reading choices: PC is offered only at an AND gate reading both parameters (the paper's use); a gate is deleted as
'constant on Z(P)' only when it reads the two members of a pair directly; identification only for parameters with a
common child.  The run stops at states whose output is a constant or a variable (the paper's stopping forms).
Search: by layers of units of a used; within a layer PF moves are closed up (depth 3); each layer keeps the BEAM states
of smallest V, so the result is a lower bound on the best strategy unless the beam was never full ('exhaustive')."""
import copy, sys, itertools
from sim import St
class St2(St):
    def __init__(s):
        super().__init__(); s.pairs = {}          # frozenset({x, y}) -> {x: al, y: be}: constraint (x+al)(y+be) = 0
    def is_paired(s, x): return any(x in p for p in s.pairs)
    def m(s): return len(s.params)
    def a(s): return len(s.params) - len(s.pairs)
    def V(s): return s.size() + 4 * len(s.pairs) + 6 * sum(1 for x in s.params if not s.is_paired(x) and s.deg(x) >= 1)
    def pair_rule(s):
        """delete gates that read both members of a pair and are constant on the three allowed points"""
        for n, (tt, a, b) in list(s.gates.items()):
            if a[0] != 'v' or b[0] != 'v' or a[1] == b[1]: continue
            pr = s.pairs.get(frozenset({a[1], b[1]}))
            if pr is None: continue
            bad = (1 - pr[a[1]], 1 - pr[b[1]])
            vals = {tt[2 * x + y] for x in (0, 1) for y in (0, 1) if (x, y) != bad}
            if len(vals) == 1:
                del s.gates[n]; s.subst(n, ('c', vals.pop())); return True
        return False
    def norm(s):
        while True:
            s.normalize()
            if not s.pair_rule(): break
    def sig(s):
        return (tuple(sorted(s.params)), tuple(sorted((n, tuple(sorted(vs)), c) for n, (vs, c) in s.eqs.items())),
                tuple(sorted(s.gates.items())), tuple(sorted((tuple(sorted(p.items())) for p in s.pairs.values()))), s.out)
    def terminal(s):
        return s.out is None or s.out[0] == 'const' or s.out[0] not in s.gates
def from_st(t):
    s = St2(); s.params = set(t.params); s.aux = set(t.aux); s.eqs = dict(t.eqs); s.gates = dict(t.gates); s.out = t.out
    return s
def unit_moves(s):
    unp = sorted(x for x in s.params if not s.is_paired(x))
    for x in unp:
        if s.deg(x) == 0: continue
        for c in (0, 1): yield f'{x}:={c}', (lambda st, x=x, c=c: (st.params.discard(x), st.subst(x, ('c', c))))
    try: form = s.solved()
    except AssertionError: form = {}
    for v in sorted(s.aux):
        for x in sorted(form.get(v, ())):
            if s.is_paired(x): continue
            for c in (0, 1):
                yield f'{v}:={c}/{x}', (lambda st, v=v, x=x, c=c: (st.params.discard(x), st.aux.add(x), st.aux.discard(v), st.subst(v, ('c', c))))
            break                                   # one exchange partner per auxiliary variable is enough for the count
    ch = {x: set(s.children(x)) for x in unp}
    for i, x in enumerate(unp):
        for y in unp[i + 1:]:
            if not (ch[x] & ch[y]): continue
            for c in (0, 1): yield f'{x}:={y}+{c}', (lambda st, x=x, y=y, c=c: (st.params.discard(x), st.subst(x, ('l', y, c))))
    for n, (tt, a, b) in s.gates.items():           # PC at an AND-type gate reading two unpaired parameters
        if a[0] == 'v' and b[0] == 'v' and a[1] != b[1] and a[1] in unp and b[1] in unp:
            for al in (0, 1):
                for be in (0, 1):
                    bad = (1 - al, 1 - be)
                    if len({tt[2 * x + y] for x in (0, 1) for y in (0, 1) if (x, y) != bad}) == 1:
                        yield f'pair({a[1]}+{al},{b[1]}+{be})', (lambda st, x=a[1], y=b[1], al=al, be=be: st.pairs.__setitem__(frozenset({x, y}), {x: al, y: be}))
def free_moves(s):
    for p, pr in list(s.pairs.items()):
        x, y = sorted(p)
        yield f'{x}<-{pr[x]}', (lambda st, p=p, x=x, c=pr[x]: (st.pairs.pop(p), st.params.discard(x), st.subst(x, ('c', c))))
        yield f'{y}<-{pr[y]}', (lambda st, p=p, y=y, c=pr[y]: (st.pairs.pop(p), st.params.discard(y), st.subst(y, ('c', c))))
        c = pr[x] ^ pr[y] ^ 1
        yield f'{x}<-{y}+{c}', (lambda st, p=p, x=x, y=y, c=c: (st.pairs.pop(p), st.params.discard(x), st.subst(x, ('l', y, c))))
def apply(s, f):
    st = copy.deepcopy(s); f(st)
    try: st.norm()
    except AssertionError: return None
    return st
def search(s0, beam, maxu, verbose=True):
    s0 = from_st(s0); s0.norm(); V0 = s0.V(); a0 = s0.a()
    layer = {s0.sig(): (s0, [])}; best_by_u = {}; exhaustive = True
    for u in range(0, maxu + 1):
        # close under PF moves
        frontier = dict(layer)
        for _ in range(3):
            new = {}
            for sg, (st, path) in frontier.items():
                if st.terminal(): continue
                for name, f in free_moves(st):
                    t = apply(st, f)
                    if t is None: continue
                    g = t.sig()
                    if g not in layer and g not in new: new[g] = (t, path + [(name, st.V() - t.V(), 0)])
            layer.update(new); frontier = new
            if not new: break
        live = [(st, path) for st, path in layer.values() if not st.terminal()]      # collapsed states are the paper's stopping case
        if not live: break
        bestV = min(st.V() for st, _ in live); st, path = min(live, key=lambda q: q[0].V())
        best_by_u[u] = (V0 - bestV, path, st)
        if verbose:
            print(f'  units {u}: states {len(live)}; best total pay {V0 - bestV} (surplus over 10 per unit: {V0 - bestV - 10 * u}); '
                  f'that state: {st.a()} = a, {st.size()} gates and equations, {len(st.pairs)} pairs', flush=True)
        if len(live) > beam:
            exhaustive = False
            live = sorted(live, key=lambda q: q[0].V())[:beam]
        nxt = {}
        for st, path in live:
            if st.terminal(): continue
            for name, f in unit_moves(st):
                t = apply(st, f)
                if t is None: continue
                g = t.sig()
                if g not in nxt or t.V() < nxt[g][0].V(): nxt[g] = (t, path + [(name, st.V() - t.V(), 1)])
        layer = nxt
        if not layer: break
    return best_by_u, exhaustive
if __name__ == '__main__':
    from sim2 import build2
    from sim3 import build4
    from sim4 import build2top
    which = sys.argv[1]; N = int(sys.argv[2]); beam = int(sys.argv[3]); maxu = int(sys.argv[4])
    s0 = {'build2': lambda: build2(N), 'build4': lambda: build4(N), 'build2top': lambda: build2top(N, 2)}[which]()
    print(f'{which}, N = {N}: {len(s0.params)} parameters, {s0.size()} gates and equations; beam {beam}')
    best, ex = search(s0, beam, maxu)
    u = max(best); pay, path, st = best[u]
    print(f'search {"exhaustive" if ex else "NOT exhaustive (beam was full)"}; best path to {u} units:')
    print('   ' + ' ; '.join(f'{n} [{p:+d}{"" if da else ", free"}]' for n, p, da in path))
