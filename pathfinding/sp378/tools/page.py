#!/usr/bin/env python3
"""Render the 378 statement graph as one self-contained HTML page.
Usage: page.py DATA_DIR OUT.html"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import map as M  # noqa: E402

TARGETS = ["p-ne-np", "np-not-ppoly", "np-not-nc1", "nqp-not-nc1"]
CHAINS = ["mcsp-param", "model", "conclusion", "proof-system", "claims-2026"]
CHAIN_NAMES = {"mcsp-param": "MCSP, by size parameter", "model": "Explicit bounds, by model",
               "conclusion": "Class separations", "proof-system": "Proof systems", "claims-2026": "2026 claims (unrefereed)"}


def main():
    d, out = sys.argv[1], sys.argv[2]
    nodes, edges, origin, errs = M.load(d)
    errs = M.check(nodes, edges, errs)
    prov = M.closure(nodes, edges, set())
    routes = {}
    for t in TARGETS:
        if t in nodes:
            routes[t] = [{"cost": c, "start": s, "anchors": a, "chain": [[e["from"], e["to"], e.get("kind"), e.get("status"), e.get("source", "")] for e in ch]}
                         for c, s, a, ch in M.paths(nodes, edges, t, 4)]
    data = {
        "nodes": {i: {k: n.get(k) for k in ("statement", "kind", "model", "problem", "param", "size", "status", "evidence", "source", "barriers", "barrier_source", "note", "axis")} | {"proven": i in prov} for i, n in nodes.items()},
        "edges": [{k: e.get(k) for k in ("from", "to", "kind", "status", "evidence", "source", "note")} for e in edges],
        "chains": [[c, CHAIN_NAMES.get(c, c)] for c in CHAINS],
        "routes": routes, "targets": TARGETS,
        "problems": len(errs),
        "frontier": [[i, ps] for i, ps, _ in M.frontier(nodes, edges)],
        "ordered": ["mcsp-param"],
    }
    blob = json.dumps(data).replace("</", "<\\/")
    tpl = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "page_template.html")).read()
    open(out, "w").write(tpl.replace("/*DATA*/null", blob))
    print(f"wrote {out}: {len(nodes)} nodes, {len(edges)} edges, {len(errs)} check problems")


if __name__ == "__main__":
    main()
