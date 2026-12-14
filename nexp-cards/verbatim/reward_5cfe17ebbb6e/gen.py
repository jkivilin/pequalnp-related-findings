#!/usr/bin/env python3
"""Project 270 rung 1 (self-contained; python3 -I gen.py > Reward.lean).  Builds an integer step-function
certificate for `reward` on the 34 cells cell(x) = min(floor(32x+1), 33) and writes the Lean file.
All table entries are natural numbers in units of 1/Dn, Dn = 7*2^20.  Every inequality that the Lean file proves
by `decide` is asserted here as well."""
import sys
from fractions import Fraction as Fr
D7 = 2 ** 20; Dn = 7 * D7; NC = 34
def dm(i, j): return 32 if j == 33 else min(32, j + 1 - i)
def stage(k, G):
    """G(i, j): next value (integer).  Returns lists F, Ap, An, B."""
    F = []; Ap = []; An = []; B = []
    for i in range(NC):
        if i == 33:
            F.append(Dn); Ap.append(Dn); An.append(0); B.append(0); continue
        js = range(i, min(33, i + 32) + 1)
        pts = [(dm(i, j), G(i, j)) for j in js]
        num = 16 * k - i - 1; den = 16 * (64 - k)
        m32 = Fr(32 * num, den)                                   # mu at the right end of the cell, in units of 1/32
        best = None
        cands = [Fr(0)]
        for (d1, v1) in pts:
            for (d2, v2) in pts:
                if d2 > d1 and v2 >= v1: cands.append(Fr(32 * (v2 - v1), d2 - d1))   # slope per unit of delta
        for b in cands:
            bi = b.numerator // b.denominator                     # integer slope, rounded down
            a = min((32 * v - bi * d) // 32 for d, v in pts)      # largest integer intercept
            f = (a * den + bi * num) // den
            if best is None or f > best[0]: best = (f, a, bi)
        f, a, bi = best
        assert f >= 0 and bi >= 0
        F.append(f); B.append(bi); Ap.append(max(a, 0)); An.append(max(-a, 0))
    # the checks the Lean file makes
    for i in range(NC):
        for j in range(i, min(33, i + 32) + 1):
            assert Ap[i] * 32 + B[i] * dm(i, j) <= 32 * G(i, j) + An[i] * 32
        if i <= 32: assert F[i] * (16 * (64 - k)) + An[i] * (16 * (64 - k)) <= Ap[i] * (16 * (64 - k)) + B[i] * (16 * k - i - 1)
    assert B[33] == 0 and F[33] + An[33] <= Ap[33]
    return F, Ap, An, B
G13 = lambda i, j: (3 * D7 if i >= 1 else 0) + (4 * D7 if j == 33 else 0)
tabs = {}
tabs[13] = stage(13, G13)
for k in range(12, 7, -1):
    Fn = tabs[k + 1][0]
    tabs[k] = stage(k, lambda i, j, Fn=Fn: Fn[j])
assert all(363 * Dn <= 1000 * v for v in tabs[8][0])
sys.stderr.write("certified bound: %.6f\n" % (min(tabs[8][0]) / Dn))
L = lambda xs: "[" + ", ".join(str(v) for v in xs) + "]"
out = []
w = out.append
w("import Mathlib\nopen Finset\n")
w("/-! Card 5cfe17ebbb6e: the author's statement `reward`, verbatim, proved by an explicit step-function")
w("certificate on the 34 cells `cell x = min ⌊32x+1⌋₊ 33`. Tables are in units of `1/(7·2^20)`; they were produced")
w("by `gen.py`. The finite checks are proved by `decide`. -/\n")
w("namespace SP270R\n")
w(open(sys.argv[1]).read() if len(sys.argv) > 1 else "")
for k in range(8, 14):
    F, Ap, An, B = tabs[k]
    for nm, t in (("F", F), ("Ap", Ap), ("An", An), ("B", B)):
        w(f"def {nm}{k} (i : ℕ) : ℕ := ({L(t)} : List ℕ).getD i 0")
w(f"def G13 (i j : ℕ) : ℕ := (if 1 ≤ i then {3 * D7} else 0) + (if j = 33 then {4 * D7} else 0)\n")
for k in range(8, 14):
    g = "G13 i j" if k == 13 else f"F{k+1} j"
    w(f"set_option maxRecDepth 100000 in\ntheorem chk{k} : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 →\n    Ap{k} i * 32 + B{k} i * dm i j ≤ 32 * {g} + An{k} i * 32 := by decide")
    w(f"set_option maxRecDepth 100000 in\ntheorem rel{k} : ∀ i ≤ 32, F{k} i * (16 * (64 - {k})) + An{k} i * (16 * (64 - {k})) ≤\n    Ap{k} i * (16 * (64 - {k})) + B{k} i * (16 * {k} - i - 1) := by decide")
    w(f"theorem top{k} : B{k} 33 = 0 ∧ F{k} 33 + An{k} 33 ≤ Ap{k} 33 := by decide\n")
w(f"set_option maxRecDepth 100000 in\ntheorem low8 : ∀ i ≤ 33, 363 * {Dn} ≤ 1000 * F8 i := by decide\n")
w("end SP270R\n")
w(open(sys.argv[2]).read() if len(sys.argv) > 2 else "")
print("\n".join(out))
