"""Check D1 quotes against the extracted paper texts: share of 4-word plain-text windows found."""
import re
import sys
from pathlib import Path

papers = {
    "1": "arxiv_2312.08163", "2": "arxiv_2609.23015", "3": "arxiv_2610.00837",
    "4": "eccc_TR26-316", "5": "eccc_TR26-055", "6": "eccc_TR26-055",
    "7a": "arxiv_2612.22450", "7b": "arxiv_2610.40397", "7c": "arxiv_2612.06123",
}


def norm(s):
    s = s.replace("’", "'").replace("‘", "'").replace("“", '"').replace("”", '"')
    s = re.sub(r"-\s*\n\s*", "", s)
    s = re.sub(r"[^A-Za-z']+", " ", s).lower()
    return " ".join(s.split())


base = Path(sys.argv[1])
texts = {}
for key, name in papers.items():
    t = ""
    for suf in (".raw.txt", ".txt"):
        p = base / (name + suf)
        if p.exists():
            t += " " + norm(p.read_text(errors="replace"))
    texts[key] = t

doc = Path(sys.argv[2]).read_text()
section = None
for block in re.split(r"\n(?=## |\d[a-g]\. |- 7[a-g]\. )", doc):
    m = re.match(r"## (\d)\.", block) or re.match(r"(\d)[a-g]\. ", block)
    m7 = re.match(r"- (7[a-c])\. ", block)
    if m7:
        section = m7.group(1)
    elif m:
        section = m.group(1)
    if section not in texts:
        continue
    for q in re.findall(r'"([^"]{40,})"', block, flags=re.S):
        words = norm(q).split()
        wins = [" ".join(words[i:i + 4]) for i in range(0, max(1, len(words) - 3), 2)]
        hit = sum(1 for w in wins if w in texts[section])
        ratio = hit / len(wins)
        flag = "OK " if ratio >= 0.8 else "LOW"
        print(f"{flag} {section:>3} {ratio:.2f} {q[:70]!r}")
