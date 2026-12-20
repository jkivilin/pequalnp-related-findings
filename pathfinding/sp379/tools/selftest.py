"""Self-test of lut.py on known values. Usage: selftest.py (prints ALL OK or fails)."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lut  # noqa: E402


def parity(N):
    return sum(1 << r for r in range(1 << N) if bin(r).count("1") & 1)


def maj3():
    return sum(1 << r for r in range(8) if bin(r).count("1") >= 2)


checks = [
    ("parity4, B2 (l=2)", lut.synth(parity(4), 4, 2, None, 60), 3),
    ("parity5, l=3", lut.synth(parity(5), 5, 3, None, 60), 2),
    ("parity6, l=3", lut.synth(parity(6), 6, 3, None, 60), 3),          # ceil(5/2)
    ("maj3, B2", lut.synth(maj3(), 3, 2, None, 60), 4),                 # known: 4 gates over the full basis
    ("maj3, l=3", lut.synth(maj3(), 3, 3, None, 60), 1),
    ("parity5, B2 + 1 gate of fan-in 3 (q=1)", lut.synth(parity(5), 5, 3, 1, 60), 3),
    ("parity5, mixed with q=0 equals B2", lut.synth(parity(5), 5, 3, 0, 60), 4),
    ("parity6 by CEGAR, l=3", lut.synth(parity(6), 6, 3, None, 60, cegar=True), 3),
]
ok = True
# the q limit under UNSAT: parity of 7 bits with fan-in-2 gates plus ONE gate of fan-in 3 needs 5 gates,
# so 4 gates must be UNSAT with q = 1 (and SAT with q = 2: 7 - 1 - 2 = 4)
res1, _, _ = lut.call(parity(7), 7, 4, 3, 1, range(128), 300)
res2, g2, _ = lut.call(parity(7), 7, 4, 3, 2, range(128), 300)
good = res1 == "UNSAT" and res2 == "SAT" and lut.evaluate(g2, 7) == parity(7)
ok &= good
print(("ok  " if good else "FAIL"), "parity7, 4 gates: q=1", res1, "(want UNSAT); q=2", res2, "(want SAT)")
for name, rec, want in checks:
    good = rec["size"] == want
    ok &= good
    print(("ok  " if good else "FAIL"), name, "size", rec["size"], "want", want, "log", rec["log"])
print("ALL OK" if ok else "FAILED")
