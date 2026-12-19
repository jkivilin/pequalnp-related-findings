#!/usr/bin/env python3
"""Statement graph for project 378: load data/*.yaml, validate, and answer navigation queries.

Usage: map.py DATA_DIR CMD [ARGS]
  check                 validate schema, ids, sources, and status consistency
  frontier              proven nodes with an open (or claimed) out-neighbour
  path TARGET [K]       K cheapest chains into TARGET; anchored starts (strengthening a proven node) first
  boundary              per chain (axis.chain): last proven and first blocked position
  unlock ID             nodes that would become proven if ID were proven
  export OUT.json       graph plus derived fields, for the page
An edge always means "from implies to". Status 'claimed' never counts as proven.
"""
import glob
import heapq
import json
import os
import sys

import yaml

STATUS = {"proven", "open", "refuted", "claimed"}
EVID = {"cited", "by-hand", "lean", "mem"}
EKIND = {"magnification", "trivial", "reduction", "relativizes", "equivalence"}
ESTATUS = {"proven", "claimed", "open"}
BARRIERS = {"locality", "natural-proofs", "relativization", "algebrization"}


def load(d):
    nodes, edges, origin = {}, [], {}
    errs = []
    for f in sorted(glob.glob(os.path.join(d, "*.yaml"))):
        doc = yaml.safe_load(open(f)) or {}
        for n in doc.get("nodes", []) or []:
            i = n.get("id")
            if i in nodes:
                errs.append(f"duplicate node id {i} in {os.path.basename(f)} (first in {origin[i]})")
                continue
            nodes[i] = n
            origin[i] = os.path.basename(f)
        for e in doc.get("edges", []) or []:
            e = dict(e)
            e["_file"] = os.path.basename(f)
            edges.append(e)
    return nodes, edges, origin, errs


def check(nodes, edges, errs):
    for i, n in nodes.items():
        if n.get("status") not in STATUS:
            errs.append(f"{i}: bad status {n.get('status')}")
        if n.get("evidence") not in EVID:
            errs.append(f"{i}: bad evidence {n.get('evidence')}")
        if n.get("status") != "open" and not str(n.get("source", "")).strip("- "):
            errs.append(f"{i}: status {n.get('status')} without source")
        b = n.get("barriers") or []
        if any(x not in BARRIERS for x in b):
            errs.append(f"{i}: unknown barrier in {b}")
        if b and not n.get("barrier_source"):
            errs.append(f"{i}: barriers without barrier_source")
        if not n.get("statement"):
            errs.append(f"{i}: no statement")
    for e in edges:
        tag = f"edge {e.get('from')} -> {e.get('to')} ({e['_file']})"
        for k in ("from", "to"):
            if e.get(k) not in nodes:
                errs.append(f"{tag}: unknown node {e.get(k)}")
        if e.get("kind") not in EKIND:
            errs.append(f"{tag}: bad kind {e.get('kind')}")
        if e.get("status") not in ESTATUS:
            errs.append(f"{tag}: bad status {e.get('status')}")
        if e.get("evidence") not in EVID:
            errs.append(f"{tag}: bad evidence {e.get('evidence')}")
        if e.get("status") != "open" and not str(e.get("source", "")).strip("- "):
            errs.append(f"{tag}: status {e.get('status')} without source")
    # consistency: a proven edge from a proven node forces the target proven
    derived = closure(nodes, edges, set())
    for i in derived:
        if nodes[i].get("status") == "open":
            errs.append(f"{i}: marked open but follows from proven nodes by proven edges (check the edge direction!)")
        if nodes[i].get("status") == "refuted":
            errs.append(f"{i}: marked refuted but follows from proven nodes by proven edges: contradiction")
    return errs


def closure(nodes, edges, extra):
    """Nodes provable from status-proven nodes (plus extra) along proven edges."""
    have = {i for i, n in nodes.items() if n.get("status") == "proven"} | set(extra)
    out = {}
    for e in edges:
        if e.get("status") == "proven":
            out.setdefault(e["from"], []).append(e["to"])
    stack = list(have)
    while stack:
        u = stack.pop()
        for v in out.get(u, []):
            if v in nodes and v not in have:
                have.add(v)
                stack.append(v)
    return have


def frontier(nodes, edges):
    """Non-proven nodes that strengthen a proven node (a proven trivial edge node => proven node).
    These are the next steps beyond what is known; returns (node, proven nodes it strengthens, out-edges)."""
    prov = closure(nodes, edges, set())
    anc = anchors(nodes, edges, prov)
    res = []
    for i, ps in sorted(anc.items()):
        res.append((i, ps, [e for e in edges if e["from"] == i and e.get("kind") != "trivial" or (e["from"] == i and e["to"] not in prov)]))
    return res


def anchors(nodes, edges, prov):
    """For a non-proven node, the proven nodes it strengthens: trivial proven edges node => proven node."""
    out = {}
    for e in edges:
        if e.get("kind") == "trivial" and e.get("status") == "proven" and e["to"] in prov and e["from"] not in prov:
            out.setdefault(e["from"], []).append(e["to"])
    return out


def paths(nodes, edges, target, k=5):
    """Cheapest chains START => ... => TARGET along implication edges (not trivial-weakening ones).
    Cost = non-proven nodes + non-proven edges on the chain, target excluded. Ties: anchored starts
    (strengthening a proven node) first. Cost does not measure how large a gap is (N^2.01 vs N^1.99 counts
    the same as N^3.01 vs N^1.99): read the start node's statement and barriers."""
    prov = closure(nodes, edges, set())
    anc = anchors(nodes, edges, prov)
    inc = {}
    for e in edges:
        inc.setdefault(e["to"], []).append(e)
    res = []
    # enumerate simple backward chains up to depth 8 (graphs here are small)
    def walk(v, chain, seen):
        mids = [v] + [e["to"] for e in chain][:-1]  # the target itself is not counted
        cost = sum(0 if c in prov else 1 for c in mids) + sum(0 if e.get("status") == "proven" else 1 for e in chain)
        res.append((cost, 0 if v in anc or v in prov else 1, v, list(chain)))
        if len(chain) >= 8:
            return
        for e in inc.get(v, []):
            u = e["from"]
            if u in seen:
                continue
            walk(u, [e] + chain, seen | {u})
    walk(target, [], {target})
    res.sort(key=lambda r: (r[0], r[1], len(r[3])))  # cost first, then anchored, then length
    out, seenstart = [], set()
    for r in res:
        if r[2] == target or r[2] in seenstart:
            continue
        seenstart.add(r[2])
        out.append((r[0], r[2], anc.get(r[2], []), r[3]))
        if len(out) >= k:
            break
    return out


def boundary(nodes, edges):
    prov = closure(nodes, edges, set())
    chains = {}
    for i, n in nodes.items():
        ax = n.get("axis") or {}
        if ax.get("chain") is not None and n.get("kind") != "upper-bound":
            chains.setdefault(ax["chain"], []).append((ax.get("pos", 0), i))
    res = {}
    for c, lst in chains.items():
        lst.sort()
        last_proven = None
        first_blocked = None
        for p, i in lst:
            if i in prov:
                last_proven = (p, i)
            if first_blocked is None and (nodes[i].get("barriers") or []) and i not in prov:
                first_blocked = (p, i)
        res[c] = {"positions": [(p, i, "proven" if i in prov else nodes[i].get("status"), nodes[i].get("barriers") or []) for p, i in lst],
                  "last_proven": last_proven, "first_blocked": first_blocked}
    return res


def main():
    d, cmd = sys.argv[1], sys.argv[2]
    nodes, edges, origin, errs = load(d)
    if cmd == "check":
        errs = check(nodes, edges, errs)
        print(f"{len(nodes)} nodes, {len(edges)} edges, {len(errs)} problems")
        for x in errs:
            print("  " + x)
        sys.exit(1 if errs else 0)
    if cmd == "frontier":
        fr = frontier(nodes, edges)
        if not fr:
            print("no open node strengthens a proven one (add trivial edges stronger => weaker)")
        for i, ps, outs in fr:
            n = nodes[i]
            print(f"{i} ({n.get('status')}, barriers {n.get('barriers') or []}) strengthens proven {ps}")
            print(f"    {n.get('statement')}")
            for e in outs:
                print(f"    => {e['to']} [{e.get('kind')}, {e.get('status')}]")
    elif cmd == "path":
        prov = closure(nodes, edges, set())
        rs = paths(nodes, edges, sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 5)
        if not rs:
            print("no chain into", sys.argv[3])
        for cost, start, anc, chain in rs:
            print(f"cost {cost}: start {start} ({'proven' if start in prov else nodes[start].get('status')}, barriers {nodes[start].get('barriers') or []})" + (f", strengthens proven {anc}" if anc else ""))
            for e in chain:
                t = nodes[e["to"]]
                print(f"    => {e['to']}  [{e.get('kind')}, edge {e.get('status')}: {e.get('source')}]  node {'proven' if e['to'] in prov else t.get('status')}, barriers {t.get('barriers') or []}")
    elif cmd == "boundary":
        for c, r in boundary(nodes, edges).items():
            print(f"chain {c}: last proven {r['last_proven']}, first blocked {r['first_blocked']}  (meaningful only where pos orders by strength)")
            for p, i, s, b in r["positions"]:
                print(f"    {p:>4} {s:<8} {i}  {','.join(b)}")
    elif cmd == "unlock":
        x = sys.argv[3]
        before = closure(nodes, edges, set())
        after = closure(nodes, edges, {x})
        for i in sorted(after - before - {x}):
            print(f"{i}: {nodes[i].get('statement')}")
    elif cmd == "export":
        prov = closure(nodes, edges, set())
        out = {"nodes": [dict(n, derived_proven=(i in prov), file=origin[i]) for i, n in nodes.items()],
               "edges": edges, "frontier": [[i, ps] for i, ps, _ in frontier(nodes, edges)],
               "boundary": boundary(nodes, edges)}
        json.dump(out, open(sys.argv[3], "w"), indent=1, default=str)
        print("wrote", sys.argv[3])
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
