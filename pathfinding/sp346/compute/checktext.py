"""Check texts/proposal.txt against the brief: <= 2000 bytes, ASCII, first line 'Scope: ...', banned words,
no machine paths, every sentence with a claim carries a label, hub card ids named."""
import os
import re
import sys

p = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "texts", "proposal.txt")
raw = open(p, "rb").read()
txt = raw.decode("ascii")  # raises if not ASCII
errs = []
if len(raw) > 2000:
    errs.append("too long: %d bytes" % len(raw))
if not txt.startswith("Scope: "):
    errs.append("first line must start with 'Scope: '")
banned = ["loophole", "unchecked", "unenforced", "circumvent", "replay", "gets around", "goes past",
          "slips through", "without a check", "leaks", "account"]
for w in banned:
    if w in txt.lower():
        errs.append("banned word: " + w)
if re.search(r"(~/|/home/|\.lean\b|\.py\b|\.md\b|\.txt\b|[A-Za-z]:\\)", txt):
    errs.append("machine path or file name")
if not re.search(r"\b[0-9a-f]{12}\b", txt):
    errs.append("no hub card id")
body = "\n".join(l for l in txt.splitlines()[1:] if not l.startswith("Cards:"))
bad_labels = re.findall(r"\[(?!Lean|by hand|computed|cited)[^\]]*\]", body)
errs += ["unknown label: " + b for b in bad_labels]
flat = re.sub(r"\[(Lean|by hand|computed|cited)[^\]]*\]", "[L]", body)
flat = re.sub(r"\b(Sec|Thm|Cor|rev)\.", r"\1", flat)
for s in re.split(r"(?<=[.;])\s+(?=[A-Z])", flat):
    s = s.strip()
    if s and "[L]" not in s:
        errs.append("unlabelled: " + s[:80])
first_words = [l.split()[0] for l in re.split(r"(?<=[.])\s+", body) if l.strip()]
imper = {"Add", "Take", "Use", "Run", "See", "Check", "Prove", "Post", "Put", "Make", "Let", "Note", "Consider", "Read"}
for w in first_words:
    if w in imper:
        errs.append("imperative opening: " + w)
print("bytes:", len(raw))
print("\n".join(errs) if errs else "OK")
sys.exit(1 if errs else 0)
