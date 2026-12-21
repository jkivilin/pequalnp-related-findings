#!/usr/bin/env python3
"""Render the hardness-profile chart as one self-contained HTML page.
Usage: chart.py DATA.json OUT.html
Checks the data against SCHEMA.md (kinds, status, evidence, no "mem", sources present) and refuses to
write on a violation. Self-contained (standard library only)."""
import json
import os
import subprocess
import sys

KINDS = {"curve", "region", "point", "hline", "bandpoint", "target", "condition", "bandline2", "note"}
LOCAL = {"sp384", "sp385", "by", "scope"}   # first words of sources that are not paper short names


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
        if it.get("evidence") not in ("cited", "by-hand", "lean", "computed"):
            errs.append(f"{i}: bad evidence")
        for k in ("label", "statement", "source"):
            if not it.get(k):
                errs.append(f"{i}: missing {k}")
        if it.get("kind") in ("point", "hline") and not (0 <= it.get("phi", -1) <= 1):
            errs.append(f"{i}: phi out of range")
        if it.get("kind") in ("bandpoint", "target", "bandline2") and not (0 <= it.get("tau", -1) <= 0.5):
            errs.append(f"{i}: tau out of range")
        first = (it.get("source") or "?").split()[0].rstrip(",;:")
        if first not in data.get("sources", {}) and first not in LOCAL:
            errs.append(f"{i}: source does not start with a known short name: {first}")
        if not all(ord(c) < 128 for c in json.dumps(it, ensure_ascii=False)):
            errs.append(f"{i}: non-ASCII text")
    if errs:
        print("\n".join(errs))
        return 1
    data["built"] = subprocess.run(["date", "-u", "+%Y-%m-%d %H:%M UTC"], capture_output=True, text=True).stdout.strip()
    blob = json.dumps(data).replace("</", "<\\/")
    tpl = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "chart_template.html")).read()
    open(out, "w").write(tpl.replace("/*DATA*/null", blob))
    print(f"wrote {out}: {len(data['items'])} landmarks, 0 check problems")
    return 0


if __name__ == "__main__":
    sys.exit(main())
