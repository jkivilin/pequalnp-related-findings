"""Check that every '- B:', '- Q:', '- A:' quote in D1.md occurs in the text file named in the
block header '[papers/...]'. Comparison ignores whitespace, page-number lines, accents and
unprintable glyphs (pdftotext drops some math symbols)."""
import re
import unicodedata
import sys
import os

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
src = open(os.path.join(root, "D1.md"), encoding="utf-8").read()


def norm(s):
    # drop page-number lines, decompose accents, drop combining marks, private-use and control
    # glyphs, then all whitespace
    s = "\n".join(l for l in s.splitlines() if not re.fullmatch(r"\s*\d+\s*", l))
    s = unicodedata.normalize("NFKD", s)
    s = "".join(c for c in s if unicodedata.category(c) not in ("Mn", "Co", "Cc", "Cf"))
    return re.sub(r"\s+", "", s)


cur = None
cache = {}
bad = ok = 0
for line in src.splitlines():
    m = re.match(r"^### .*\[(papers/[^\]]+)\]\s*$", line)
    if m:
        cur = m.group(1)
        if cur not in cache:
            cache[cur] = norm(open(os.path.join(root, cur), encoding="utf-8", errors="replace").read())
        continue
    m = re.match(r'^- ([BQA]): "(.*)"\s*$', line)
    if m and cur:
        q = m.group(2)
        if norm(q) in cache[cur]:
            ok += 1
        else:
            bad += 1
            print("NOT FOUND in", cur, ":", m.group(1), q[:120])
print("quotes found: %d, not found: %d" % (ok, bad))
sys.exit(1 if bad else 0)
