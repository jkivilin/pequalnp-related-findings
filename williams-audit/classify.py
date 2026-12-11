#!/usr/bin/env python3
"""Classify every fetched node and compute which nodes are fully backed by judged Lean hand-ins.
A node is BACKED if
  - it has result 'proved' or 'refuted' (a judged hand-in; a refuted task is imported as the proved negation) and every rest it imports is BACKED, or
  - one of its certified splits has all children BACKED (and its rests are BACKED)."""
import json, glob, sys, collections
N = {}
for f in glob.glob('json/*.json'):
    try: d = json.load(open(f)); N[d['id'][:12]] = d
    except Exception: print('unreadable', f)
def info(d):
    res = d.get('result') if isinstance(d.get('result'), dict) else {}
    conc = d.get('concluded') if isinstance(d.get('concluded'), dict) else {}
    ev = d['timeline']['events']
    judge = [e.get('result') for e in ev if e['kind'] == 'verdict']
    quorum = any(e['kind'] == 'quorum' for e in ev)
    return dict(kind=d.get('kind'), state=d.get('state'), result=res.get('result'), by=(res.get('by') or {}).get('account', ''), pin=res.get('pin', ''),
                conc=conc.get('as'), concby=json.dumps(conc.get('by')) if conc else '', line=conc.get('line', ''),
                judge=judge, quorum=quorum, nsplits=len(d.get('splits') or []), rests=[r['task'][:12] for r in d.get('rests') or []],
                restres={r['task'][:12]: r.get('result') for r in d.get('rests') or []}, verifier=(d.get('accept') or {}).get('verifier'),
                text=((d.get('ask') or {}).get('payload') or {}).get('text', '') if isinstance((d.get('ask') or {}).get('payload'), dict) else '',
                plain=(d.get('ask') or {}).get('plain', ''), truncated=d['timeline'].get('total', 0) > len(ev))
I = {k: info(d) for k, d in N.items()}
memo = {}
def backed(k, stack=()):
    if k in memo: return memo[k]
    if k in stack: return (False, f'cycle at {k}')
    if k not in N: return (False, f'{k} not fetched')
    i = I[k]; d = N[k]; st = stack + (k,)
    for r in i['rests']:
        b = backed(r, st)
        if not b[0]: memo[k] = (False, f'rest {r}: {b[1]}'); return memo[k]
    if i['result'] in ('proved', 'refuted') and i['state'] == 'accepted':
        memo[k] = (True, i['result']); return memo[k]
    why = f"state {i['state']}, result {i['result']}, no split"
    for n, sp in enumerate(d.get('splits') or []):
        bad = [(c[:12], backed(c[:12], st)) for c in sp['children']]
        bad = [(c, b[1]) for c, b in bad if not b[0]]
        if not bad: memo[k] = (True, f'split {sp["id"][:12]}'); return memo[k]
        why = f'split {sp["id"][:12]}: child {bad[0][0]}: {bad[0][1]}'
    memo[k] = (False, why); return memo[k]
if __name__ == '__main__':
    comb = collections.Counter((i['kind'], i['state'], i['result'], i['conc'], i['verifier'], bool(i['nsplits']), i['quorum'], tuple(sorted(set(i['judge'])))) for i in I.values())
    print(len(N), 'nodes')
    for k, v in sorted(comb.items(), key=lambda x: -x[1]): print(' ', v, k)
    for root in sys.argv[1:]:
        print(root, backed(root))
