#!/usr/bin/env python3
"""Project 373: static text scan of the eth Lean sources (no build, no Lean). Counts and
locations of constructs that could weaken a proof, outside comments and strings as far as a
line-based scan can tell. Usage: python3 -I scan.py ROOT   (ROOT = src/eth)."""
import os, re, sys
root = sys.argv[1]
pats = {
 "sorry": r"\bsorry\b", "admit": r"\badmit\b", "axiom decl": r"(^|[\s\]])(private\s+|protected\s+)?axiom\s",
 "native_decide": r"\bnative_decide\b", "ofReduceBool": r"ofReduceBool|reduceBool|Lean\.trustCompiler",
 "unsafe": r"\bunsafe\b", "implemented_by": r"implemented_by", "extern": r"@\[extern|\bextern\b",
 "opaque": r"(^|[\s\]])opaque\s", "csimp": r"@\[csimp",
 "debug option": r"set_option\s+debug\.|skipKernelTC", "macro/syntax/elab": r"(^|[\s\]])(scoped\s+|local\s+)?(macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix)\b",
 "run_cmd/#eval": r"^\s*(run_cmd|run_meta|#eval|run_elab)\b", "attribute instance override": r"^\s*attribute\s*\[.*(instance|reducible|irreducible|simp)",
 "set_option maxHeartbeats": r"set_option\s+maxHeartbeats", "precompileModules": r"precompileModules",
 "initialize": r"^\s*(builtin_)?initialize\b",
 "sorryAx": r"sorryAx", "partial def": r"\bpartial\s+def\b", "set_option (any)": r"\bset_option\b",
 "meta import": r"^\s*import\s+Lean\b|\bLean\.Elab\b|\bLean\.Meta\b|^\s*meta\s",
 "elab attribute": r"@\[\s*(command_elab|term_elab|tactic|macro|builtin_)",
 "instance decl (info)": r"(^|\s)instance\b",
}
def strip_comments(text):
    # remove block comments (nested) and line comments; keep line structure
    out = []; i = 0; depth = 0; n = len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if text[i] == "\n": out.append("\n")
            i += 1; continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n": i += 1
            continue
        out.append(text[i]); i += 1
    return "".join(out)
files = []
for d, _, fs in os.walk(root):
    for f in fs:
        if f.endswith(".lean") or f in ("lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json"):
            files.append(os.path.join(d, f))
files.sort()
hits = {k: [] for k in pats}; total_lines = 0; nlean = 0
for p in files:
    text = open(p, encoding="utf-8", errors="replace").read()
    if p.endswith(".lean"):
        nlean += 1; total_lines += text.count("\n")
        code = strip_comments(text)
    else:
        code = text
    for ln, line in enumerate(code.split("\n"), 1):
        for k, rx in pats.items():
            if re.search(rx, line):
                hits[k].append((os.path.relpath(p, root), ln, line.strip()[:110]))
print("lean files", nlean, "lines", total_lines)
for k in pats:
    hs = hits[k]; print(f"{k}: {len(hs)}")
    byfile = {}
    for f, ln, s in hs: byfile.setdefault(f, []).append((ln, s))
    for f in list(byfile)[:8]:
        for ln, s in byfile[f][:3]: print(f"    {f}:{ln}: {s}")
    if len(byfile) > 8: print(f"    ... in {len(byfile)} files")
allmods = sorted(os.path.relpath(p, root)[:-5].replace(os.sep, ".") for p in files if p.endswith(".lean"))
print("top-level lean files:", [m for m in allmods if "." not in m])
