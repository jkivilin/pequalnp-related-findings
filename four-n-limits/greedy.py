"""Follow the elimination greedily on a tight state: at each step take the single move (fix a parameter, or exchange
an auxiliary variable with a parameter and fix it) with the largest pay under the paper's flat weights,
pay = deletions + 6 * (used parameters lost), and print the sequence of pays.  Pairs are not simulated."""
import copy, sys
from sim4 import build2top
from sim3 import build4
def used(s): return sum(1 for x in s.params if s.deg(x) >= 1)
def moves(s0):
    try: form = s0.solved()
    except AssertionError: form = {}
    for x in sorted(s0.params):
        if s0.deg(x) == 0: continue
        for c in (0, 1): yield f'{x}:={c}', (lambda st, x=x, c=c: (st.params.discard(x), st.subst(x, ('c', c))))
    for v in sorted(s0.aux):
        for x in sorted(form.get(v, ())):
            for c in (0, 1):
                yield f'{v}:={c}/{x}', (lambda st, v=v, x=x, c=c: (st.params.discard(x), st.aux.add(x), st.aux.discard(v), st.subst(v, ('c', c))))
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4; h = int(sys.argv[2]) if len(sys.argv) > 2 else 2
s = build4(N) if h < 0 else build2top(N, h); pays = []; step = 0
print(f'start: {len(s.params)} parameters, {s.size()} gates and equations')
while True:
    best = None
    for name, f in moves(s):
        st = copy.deepcopy(s); f(st)
        try: st.normalize()
        except AssertionError: continue
        if st.out is None or st.out[0] == 'const' or (st.out[0] not in st.gates and st.out[0] not in st.params and st.out[0] not in st.aux): continue
        k = s.size() - st.size(); pay = k + 6 * (used(s) - used(st))
        if best is None or pay > best[0]: best = (pay, k, name, st)
    if best is None or best[1] == 0: break
    pays.append(best[0]); s = best[3]; step += 1
    print(f'  step {step}: {best[2]}: {best[1]} deletions, pay {best[0]}; left: {used(s)} used parameters, {s.size()} gates and equations')
    if step >= 40: break
print('pays:', pays, ' average', sum(pays) / max(1, len(pays)))
