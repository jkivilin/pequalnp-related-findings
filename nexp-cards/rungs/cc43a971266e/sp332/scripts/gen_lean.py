#!/usr/bin/env python3
"""Generate a Lean 4 / Mathlib file certifying a solution matrix.

For each star v: theorem  starV (a b c d : Q) : det(M with only the four
variables at v kept) = 0, by Laplace expansion (simp) and ring.
For each of the 25 required-nonzero pair sets S: one explicit integer point
supported in S with det != 0 (simp/norm_num).

Usage: python3 -I gen_lean.py FILE.json NAME OUT.lean
"""
import itertools
import json
import random
import sys
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck  # noqa: E402

rows = json.load(open(sys.argv[1]))
STAR_CLOSER = None if "--ring" not in sys.argv else "ring"
NAME = sys.argv[2]
OUT = sys.argv[3]
n = len(rows)
VARS = ["w%d%d" % e for e in ck.EDGES]


def lean_cell(x):
    if isinstance(x, str) and x.startswith("w"):
        return x
    q = Fraction(x)
    if q.denominator == 1:
        return "(%d : ℚ)" % q.numerator if q < 0 else "%d" % q.numerator
    return "(%d / %d : ℚ)" % (q.numerator, q.denominator)


def tac(name, closer):
    return ("  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,\n"
            "    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,\n"
            "    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,\n"
            "    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, %s, Matrix.of_apply,\n"
            "    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,\n"
            "    mul_one, one_mul, neg_zero, sub_zero, zero_sub]%s" % (name, ("\n  " + closer) if closer else ""))


def args_for(vals):
    out = []
    for k in range(10):
        q = Fraction(vals[k])
        out.append(("(%d)" % q.numerator) if q < 0 else str(q.numerator))
    return " ".join(out)


M = ck.parse_matrix(rows)
L = []
L.append("import Mathlib.LinearAlgebra.Matrix.Determinant.Basic")
L.append("import Mathlib.Tactic.Ring")
L.append("import Mathlib.Tactic.NormNum")
L.append("")
L.append("set_option linter.unusedSimpArgs false")
L.append("")
L.append("/-! Side project 332: a %d x %d matrix whose cells are single pair variables" % (n, n))
L.append("w_ij (pairs of the points 0..4) or rational constants.  Zeroing the variables")
L.append("outside a pair set S: det is identically zero on each of the 5 stars and nonzero")
L.append("on each of the 15 two-disjoint-pair sets and 10 triangles.  Over ℚ (infinite),")
L.append("vanishing at every rational point is the same as being the zero polynomial. -/")
L.append("")
L.append("namespace SP332")
L.append("")
L.append("/-- Arguments in the order %s. -/" % " ".join(VARS))
L.append("def %s (%s : ℚ) : Matrix (Fin %d) (Fin %d) ℚ :=" % (NAME, " ".join(VARS), n, n))
body = ";\n    ".join(", ".join(lean_cell(x) for x in r) for r in rows)
L.append("  !![" + body + "]")
L.append("")
star_names = []
for v in range(5):
    S = sorted(ck.STARS[v])
    names = ["a", "b", "c", "d"]
    args = []
    j = 0
    for k in range(10):
        if k in S:
            args.append(names[j])
            j += 1
        else:
            args.append("0")
    nm = "%s_star%d" % (NAME, v)
    star_names.append(nm)
    L.append("/-- Star at point %d: only %s kept. -/" % (v, ", ".join(VARS[k] for k in S)))
    L.append("theorem %s (a b c d : ℚ) : (%s %s).det = 0 := by" % (nm, NAME, " ".join(args)))
    L.append(tac(NAME, STAR_CLOSER))
    L.append("")
rng = random.Random(3)
pos_names = []
pos_data = []
for kind, fam in (("pair", ck.MATCHINGS), ("tri", ck.TRIANGLES)):
    for S in fam:
        for _ in range(500):
            vals = [Fraction(rng.randint(1, 3)) if k in S else Fraction(0) for k in range(10)]
            d = ck.det_numeric(M, vals)
            if d != 0:
                break
        else:
            raise SystemExit("no witness for %s" % sorted(S))
        tag = "_".join(VARS[k] for k in sorted(S))
        nm = "%s_%s_%s" % (NAME, kind, tag)
        pos_names.append(nm)
        pos_data.append((args_for(vals), d))
        L.append("theorem %s : (%s %s).det = %s := by" % (nm, NAME, args_for(vals),
                                                         ("(%s)" % d) if d < 0 else str(d)))
        L.append(tac(NAME, "norm_num"))
        L.append("")
L.append("/-- All 30 conditions together: the five star identities and one nonzero")
L.append("evaluation inside each of the 25 required pair sets. -/")
L.append("theorem %s_spec :" % NAME)
conj = []
for v in range(5):
    S = sorted(ck.STARS[v])
    conj.append("(∀ a b c d : ℚ, (%s %s).det = 0)" % (
        NAME, " ".join(("abcd"[S.index(k)] if k in S else "0") for k in range(10))))
for nm, (args, d) in zip(pos_names, pos_data):
    conj.append("(%s %s).det ≠ 0" % (NAME, args))
L.append("    " + " ∧\n    ".join(conj) + " := by")
L.append("  refine ⟨%s, %s⟩" % (", ".join(star_names),
         ", ".join("by rw [%s]; norm_num" % nm for nm in pos_names)))
L.append("")
L.append("end SP332")
open(OUT, "w").write("\n".join(L) + "\n")
twin = OUT.replace(".lean", "_check.lean")
open(twin, "w").write("\n".join(L) + "\n\n#print axioms SP332.%s_spec\n" % NAME)
print("wrote", OUT, "stars", len(star_names), "points", len(pos_names))
