#!/usr/bin/env python3
"""Render the hardness-profile chart, with the magnification overlay, as one self-contained HTML page.
Usage: chart.py DATA.json OUT.html [THRESHOLDS.yaml]
Table rows: DATA["table"] plus the entries of THRESHOLDS.yaml named in DATA["table_from_thresholds"]
(read, not copied; DATA["table_overrides"] may replace single fields). A row or item containing "[mem]"
is refused.
Checks the data against SCHEMA.md (kinds, status, evidence, no "mem", sources present) and refuses to
write on a violation. Self-contained (standard library only)."""
import json
import os
import subprocess
import sys

KINDS = {"curve", "region", "point", "hline", "bandpoint", "target", "condition", "polycondition", "polyproven", "bandline2", "note"}
NAMES = {"exp-not-nc1": "EXP not in NC1", "nqp-not-nc1": "NQP not in NC1", "np-not-nc1": "NP not in NC1",
         "parityp-not-nc1": "parity-P not in NC1", "np-not-ppoly": "NP not in P/poly",
         "np-not-circuit-nk": "NP not in Circuit[n^k] for every k", "np-not-formula-nk": "NP not in Formula[n^k] for every k",
         "p-ne-np-parityp": "P != NP^(parity-P)"}
FIELDS = ("problem", "model", "hypothesis", "conclusion", "proven", "gap", "barrier", "source")
LOCAL = {"sp384", "sp385", "by", "scope", "thresholds"}   # first words of sources that are not paper short names


def main():
    src, out = sys.argv[1], sys.argv[2]
    data = json.load(open(src))
    errs, seen = [], set()
    for it in data["items"]:
        i = it.get("id", "?")
        if i in seen:
            errs.append(f"{i}: duplicate id")
        seen.add(i)
        if it.get("kind") not in KINDS:
            errs.append(f"{i}: unknown kind")
        if it.get("status") not in ("proven", "open", "claimed"):
            errs.append(f"{i}: bad status")
        if it.get("evidence") not in ("cited", "by-hand", "lean", "computed", "per-review"):
            errs.append(f"{i}: bad evidence")
        for k in ("label", "statement", "source"):
            if not it.get(k):
                errs.append(f"{i}: missing {k}")
        if it.get("kind") in ("point", "hline") and not (0 <= it.get("phi", -1) <= 1):
            errs.append(f"{i}: phi out of range")
        if it.get("kind") in ("polycondition", "polyproven") and not (it.get("c") in (1, 2, 3) and it.get("strip_label")):
            errs.append(f"{i}: c out of range")
        if "[mem]" in json.dumps(it):
            errs.append(f"{i}: cites memory")
        if it.get("kind") in ("bandpoint", "target", "bandline2") and not (0 <= it.get("tau", -1) <= 0.5):
            errs.append(f"{i}: tau out of range")
        first = (it.get("source") or "?").split()[0].rstrip(",;:")
        if first not in data.get("sources", {}) and first not in LOCAL:
            errs.append(f"{i}: source does not start with a known short name: {first}")
        if not all(ord(c) < 128 for c in json.dumps({k: v for k, v in it.items() if k != "strip_label"}, ensure_ascii=False)):
            errs.append(f"{i}: non-ASCII text")
    rows = [dict(r) for r in data.get("table", [])]
    if len(sys.argv) > 3 and data.get("table_from_thresholds"):
        import yaml
        th = {f["id"]: f for f in yaml.safe_load(open(sys.argv[3]))["frontiers"]}
        for i in data["table_from_thresholds"]:
            f = th.get(i)
            if f is None:
                errs.append(f"thresholds entry {i} not found")
                continue
            concl = [NAMES.get(f.get(k), f.get(k)) for k in ("conclusion", "conclusion2") if f.get(k)]
            row = {"id": "th-" + i, "problem": f.get("problem"), "model": f.get("model"),
                   "hypothesis": f.get("threshold_text"), "conclusion": "; ".join(concl) or "none stated",
                   "proven": f.get("proven_text") or "none stated", "gap": f.get("gap") or "not stated",
                   "barrier": f.get("barrier") or "none stated", "source": "thresholds entry " + i}
            row.update(data.get("table_overrides", {}).get(i, {}))
            rows.append(row)
    for r in rows:
        for k in FIELDS:
            v = r.get(k)
            if not v:
                errs.append(f"row {r.get('id')}: missing {k}")
            elif "[mem]" in str(v) or " mem" in str(v):
                errs.append(f"row {r.get('id')}: field {k} cites memory")
            elif not all(ord(ch) < 128 for ch in str(v)):
                errs.append(f"row {r.get('id')}: non-ASCII in {k}")
    if errs:
        print("\n".join(errs))
        return 1
    data["rows"] = rows
    data["built"] = subprocess.run(["date", "-u", "+%Y-%m-%d %H:%M UTC"], capture_output=True, text=True).stdout.strip()
    blob = json.dumps(data).replace("</", "<\\/")
    tpl = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "chart_template.html")).read()
    open(out, "w").write(tpl.replace("/*DATA*/null", blob))
    print(f"wrote {out}: {len(data['items'])} landmarks, {len(rows)} table rows, 0 check problems")
    return 0


if __name__ == "__main__":
    sys.exit(main())
