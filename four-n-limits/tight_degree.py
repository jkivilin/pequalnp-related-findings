"""For every degree-weight function w on the classes 1, 2, 3+ there is a state in which every single move pays at
most 4 + max(w) per unit of a.  Two states do it: build2 (sim2.py) when w2 >= w3, build4 (sim3.py) when w2 <= w3.

For each state all moves of the simulator are enumerated (fix a parameter; exchange an auxiliary variable with a
parameter and fix it; identify two parameters).  A move with k deletions and class changes c = (c1, c2, c3) pays
k - c.w.  The claim 'k - c.w <= 4 + max(w) on the whole region' is checked exactly: k <= 4, and -c.w <= max(w) on the
region, which is linear on each of the three sub-cones 'w_i is the maximum' and so only needs the 0/1 vectors there."""
import copy, itertools, sys
from sim import evaluate
from sim2 import build2
from sim3 import build4
def profiles(s0):
    form = s0.solved(); out = {}
    def run(f):
        st = copy.deepcopy(s0); f(st); st.normalize()
        k, c, _ = evaluate(s0, st); key = (k, c[1], c[2], c[3]); out[key] = out.get(key, 0) + 1
    for x in sorted(s0.params):
        for c in (0, 1): run(lambda st, x=x, c=c: (st.params.discard(x), st.subst(x, ('c', c))))
    for v in sorted(s0.aux):
        for x in sorted(form[v]):
            for c in (0, 1): run(lambda st, v=v, x=x, c=c: (st.params.discard(x), st.aux.add(x), st.aux.discard(v), st.subst(v, ('c', c))))
    ps = sorted(s0.params)
    for i, x in enumerate(ps):
        for y in ps[i + 1:]:
            for c in (0, 1): run(lambda st, x=x, y=y, c=c: (st.params.discard(x), st.subst(x, ('l', y, c))))
    return out
def holds(k, c, region):
    if k > 4: return False
    for w in itertools.product((0, 1), repeat=3):
        if not region(w): continue
        if -(c[0] * w[0] + c[1] * w[1] + c[2] * w[2]) > max(w): return False
    return True
N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
allok = True
for name, build, region, desc in (('build2', build2, lambda w: w[1] >= w[2], 'w2 >= w3'), ('build4', build4, lambda w: w[1] <= w[2], 'w2 <= w3')):
    s0 = build(N); t = copy.deepcopy(s0); t.normalize(); assert t.size() == s0.size() and t.params == s0.params
    pr = profiles(s0); bad = [(key, cnt) for key, cnt in pr.items() if not holds(key[0], key[1:], region)]
    allok &= not bad
    print(f'{name}, N = {N}: {len(s0.params)} parameters, {s0.size()} gates and equations, {sum(pr.values())} moves, {len(pr)} distinct profiles;'
          f' region {desc}: moves that can pay more than 4 + max(w): {sum(c for _, c in bad)}')
    for key, cnt in sorted(pr.items(), reverse=True)[:6]: print(f'    {cnt} moves: {key[0]} deletions, class changes {key[1:]}')
print('RESULT:', 'for every weight function on the classes 1, 2, 3+ one of the two states is tight.' if allok else 'NOT established.')
