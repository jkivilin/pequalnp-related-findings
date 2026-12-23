#!/usr/bin/env python3
"""SP465 T07 at 6 inputs, stages 2 and 3: batch driver (one process, many instances). Self-contained; needs python-sat.
Encoding = the complete-tree depth encoding of the earlier projects (leaf selectors over literals and constants, gate type, one value
variable per node and input row, child-order rule), written here as a function; with mono=True the negated literals are forbidden.
Usage: t07_stage.py MODE N JOBFILE START END OUT.jsonl
  MODE mono : for each line "HEX R" decide "monotone formula of depth R exists" (stage 2)
  MODE dm   : for each line "HEX R" decide "De Morgan formula of depth R exists"  (stage 3, on the stage-2 UNSAT classes)
  MODE ctl5 : control on 5 inputs: lines "HEX ORBIT MD": monotone at depth MD must be SAT and at MD - 1 UNSAT
A satisfiable answer is decoded and re-evaluated on all rows. Memory: one instance at a time, a few tens of MB."""
import sys, json, time
from pysat.solvers import Solver
def solve(TT, n, D, mono):
    R = 1 << n; NI = (1 << D) - 1; nlit = 2 * n + 2
    top = [0]
    def new():
        top[0] += 1; return top[0]
    val = {(v, t): new() for v in range(1, 2 * NI + 2) for t in range(R)}
    typ = {v: new() for v in range(1, NI + 1)}
    sel = {(l, j): new() for l in range(NI + 1, 2 * NI + 2) for j in range(nlit)}
    def litval(j, t):
        if j == 2 * n: return 0
        if j == 2 * n + 1: return 1
        return ((t >> (j // 2)) & 1) ^ (j & 1)
    cl = []
    for l in range(NI + 1, 2 * NI + 2):
        cl.append([sel[l, j] for j in range(nlit)])
        for j in range(nlit):
            if mono and j < 2 * n and (j & 1): cl.append([-sel[l, j]])
            for k in range(j + 1, nlit): cl.append([-sel[l, j], -sel[l, k]])
            for t in range(R): cl.append([-sel[l, j], val[l, t] if litval(j, t) else -val[l, t]])
    for v in range(1, NI + 1):
        a = typ[v]
        for t in range(R):
            x, l, r = val[v, t], val[2 * v, t], val[2 * v + 1, t]
            cl += [[-a, -l, -r, x], [-a, l, -x], [-a, r, -x], [a, -l, x], [a, -r, x], [a, l, r, -x]]
        e = new(); cl.append([e])                                   # child-order rule: left value vector <= right value vector
        for t in range(R):
            l, r = val[2 * v, t], val[2 * v + 1, t]
            cl.append([-e, -l, r])
            if t + 1 < R:
                e2 = new(); cl += [[-e, l, r, e2], [-e, -l, -r, e2]]; e = e2
    for t in range(R): cl.append([val[1, t] if (TT >> t) & 1 else -val[1, t]])
    with Solver(name="cadical153", bootstrap_with=cl) as S:
        res = S.solve()
        if not res: return False, None
        model = set(x for x in S.get_model() if x > 0)
    def build(v):
        if v > NI: return ('l', [j for j in range(nlit) if sel[v, j] in model][0])
        return ('&' if typ[v] in model else '|', build(2 * v), build(2 * v + 1))
    def ev(T, t): return litval(T[1], t) if T[0] == 'l' else ((ev(T[1], t) & ev(T[2], t)) if T[0] == '&' else (ev(T[1], t) | ev(T[2], t)))
    names = [("x%d" % (j // 2 + 1) if j % 2 == 0 else "~x%d" % (j // 2 + 1)) for j in range(2 * n)] + ["0", "1"]
    def show(T): return names[T[1]] if T[0] == 'l' else "(%s %s %s)" % (show(T[1]), T[0], show(T[2]))
    T = build(1)
    assert all(ev(T, t) == (TT >> t) & 1 for t in range(R))
    s = show(T)
    assert not (mono and '~' in s)
    return True, s
def main():
    mode, n, jobfile, start, end, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    lines = [l.split() for l in open(jobfile)][start:end]
    with open(out, 'a') as fh:
        for parts in lines:
            TT = int(parts[0], 16)
            if mode == 'ctl5':
                md = int(parts[2]); t0 = time.time()
                a, _ = solve(TT, n, md, True); b, _ = solve(TT, n, md - 1, True)
                fh.write(json.dumps(dict(tt=parts[0], md=md, sat_at_md=a, sat_below=b, ok=(a and not b), sec=round(time.time() - t0, 2))) + '\n')
            else:
                r = int(parts[1]); t0 = time.time()
                ok, f = solve(TT, n, r, mode == 'mono')
                rec = dict(tt=parts[0], depth=r, mode=mode, result='SAT' if ok else 'UNSAT', sec=round(time.time() - t0, 2))
                if ok and mode == 'dm': rec['formula'] = f
                fh.write(json.dumps(rec) + '\n')
            fh.flush()
main()
