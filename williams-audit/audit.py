#!/usr/bin/env python3
"""Audit of the Williams tree: which nodes the top theorem actually depends on, and how each is settled.
Reading of the record (ours): for an accepted hand-in, `rests` lists the OG results its proof imports (0 to 3 entries);
for other nodes `rests` is the pack of results on offer (37+ entries) and is not a dependency."""
import json, glob, hashlib, sys, collections, os
from classify import N, I
_DEFS = glob.glob(os.path.join(os.environ.get('PEQUALNP_PROOFS', 'pequalnp-proofs'), 'lean/PEqualNP/Defs/*.lean'))
assert _DEFS, 'set PEQUALNP_PROOFS to a pequalnp-proofs checkout'
HOUSE = {hashlib.sha256(open(f, 'rb').read()).hexdigest(): f.rsplit('/lean/', 1)[1] for f in _DEFS}
def cat(k):
    i = I[k]
    if i['result'] in ('proved', 'refuted'):
        how = 'quorum' if i['quorum'] and 'proved' not in i['judge'] and 'refuted' not in i['judge'] else 'hub judge'
        if i['state'] == 'accepted': return 'HAND-IN', f"{i['result']} by {i['by']} ({how})"
        return 'HAND-IN, NOT ACCEPTED', f"{i['result']} by {i['by']} ({how}); state {i['state']}"
    if i['nsplits']: return ('SPLIT' if i['state'] in ('settled', 'accepted') else 'SPLIT, NODE ' + i['state'].upper()), f"{i['nsplits']} split(s), judge {sorted(set(i['judge']))}"
    return i['state'].upper(), 'no hand-in'
memo = {}
def solve(k, stack=()):
    """returns (level, route): level 2 = backed by accepted hand-ins only, 1 = backed but uses a hand-in that is not accepted, 0 = not backed"""
    if k in memo: return memo[k]
    if k in stack or k not in N: return (0, None)
    i = I[k]; st = stack + (k,); best = (0, None)
    if i['result'] in ('proved', 'refuted'):
        if i['state'] == 'accepted':
            lv = min([2] + [solve(r, st)[0] for r in i['rests']])
            best = (lv, ('direct', i['rests']))
        else: best = (1, ('direct', []))
    if best[0] < 2:
        for sp in N[k].get('splits') or []:
            ch = [c[:12] for c in sp['children']]
            lv = min(solve(c, st)[0] for c in ch)
            if lv > best[0]: best = (lv, ('split', ch, sp['id'][:12]))
    memo[k] = best; return best
def support(root):
    out = []; seen = set()
    def go(k, dep):
        if k in seen: return
        seen.add(k); lv, route = solve(k); out.append((dep, k, lv, route))
        if route:
            for c in route[1]: go(c, dep + 1)
    go(root, 0); return out
if __name__ == '__main__':
    root = sys.argv[1]; sup = support(root)
    print(f'root {root}: level {solve(root)[0]} (2 = accepted hand-ins only, 1 = needs a hand-in that is judged proved but not accepted, 0 = not backed)')
    print(f'{len(sup)} nodes in the chosen support; by category:', dict(collections.Counter(cat(k)[0] if r and r[0] == 'direct' else ('via split' if r else 'UNBACKED') for _, k, _, r in sup)))
    for dep, k, lv, route in sup:
        c = cat(k); via = 'hand-in' + (f" importing {','.join(route[1])}" if route[1] else '') if route and route[0] == 'direct' else (f'split {route[2]}' if route else 'NONE')
        print('  ' * dep + f"{k} L{lv} [{via}] {c[1] if route and route[0] == 'direct' else ''} | {(I[k]['text'] or I[k]['plain'])[:110]}".replace('\n', ' '))
    odd = [(k, cat(k)) for _, k, lv, r in sup if lv < 2 and r and r[0] == 'direct' and I[k]['state'] != 'accepted']
    print('hand-ins in the support that are not accepted:', odd)
    bad = [(k, h) for _, k, _, _ in sup for h in ((N[k].get('accept') or {}).get('params', {}).get('paths') or {}) if h not in HOUSE]
    print('definition files pinned by support nodes that are not the house Defs files:', bad)
    print('house files pinned:', dict(collections.Counter(HOUSE[h] for _, k, _, _ in sup for h in ((N[k].get('accept') or {}).get('params', {}).get('paths') or {}) if h in HOUSE)))
    print('pins:', dict(collections.Counter(((N[k].get('result') or {}) if isinstance(N[k].get('result'), dict) else {}).get('pin') for _, k, _, r in sup if r and r[0] == 'direct')))
    print('quorum-only hand-ins in support:', [k for _, k, _, r in sup if r and r[0] == 'direct' and 'quorum' in cat(k)[1]])
    print('doubted nodes in support:', [(k, I[k]['state'], [e['kind'] + ':' + str(e.get('result')) for e in N[k]['timeline']['events'] if e['kind'] in ('doubted', 'rechecked')]) for _, k, _, _ in sup if N[k].get('doubts')])
