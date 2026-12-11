#!/usr/bin/env python3
"""Fetch the public task JSON of every node reachable from the given roots through splits, children and rests."""
import json, subprocess, sys, time, os
D = 'json'; todo = [(r, 'root', None) for r in sys.argv[1:]]; seen = {}
def get(t):
    f = os.path.join(D, t[:12] + '.json')
    if not os.path.exists(f) or os.path.getsize(f) == 0:
        subprocess.run(['curl', '-sS', '-m', '40', '-A', 'task-reader', 'https://opengoat.com/c/pnp/t/' + t[:12] + '.json', '-o', f]); time.sleep(0.25)
    try: return json.load(open(f))
    except Exception: return None
edges = []
while todo:
    t, why, frm = todo.pop()
    if frm: edges.append((frm[:12], why, t[:12]))
    if t[:12] in seen: continue
    d = get(t); seen[t[:12]] = d
    if not d: print('FETCH-FAIL', t[:12], why, frm); continue
    for i, sp in enumerate(d.get('splits') or []):
        for c in sp.get('children', []): todo.append((c if isinstance(c, str) else c.get('id') or c.get('task'), f'split{i}', t))
    for c in d.get('children') or []: todo.append((c if isinstance(c, str) else c.get('id') or c.get('task'), 'child', t))
    for r in d.get('rests') or []: todo.append((r['task'], 'rest', t))
    for r in d.get('rests_on') or []: todo.append((r if isinstance(r, str) else r.get('task') or r.get('id'), 'rests_on', t))
json.dump(edges, open('edges.json', 'w'))
print(len(seen), 'nodes;', sum(1 for v in seen.values() if not v), 'failed;', len(edges), 'edges')
