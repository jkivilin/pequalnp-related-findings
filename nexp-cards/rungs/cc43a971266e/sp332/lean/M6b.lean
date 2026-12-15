import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
  nexp-cards/rungs/cc43a971266e/sp332/lean/M6b.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_1941c027.
-/

set_option linter.unusedSimpArgs false

/-! Side project 332: a 6 x 6 matrix whose cells are single pair variables
w_ij (pairs of the points 0..4) or rational constants.  Zeroing the variables
outside a pair set S: det is identically zero on each of the 5 stars and nonzero
on each of the 15 two-disjoint-pair sets and 10 triangles.  Over ℚ (infinite),
vanishing at every rational point is the same as being the zero polynomial. -/

namespace SP332

/-- Arguments in the order w01 w02 w03 w04 w12 w13 w14 w23 w24 w34. -/
def M6b (w01 w02 w03 w04 w12 w13 w14 w23 w24 w34 : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  !![w01, w04, w12, w02, w24, w14;
    w12, w01, 1, 1, w13, w24;
    w23, w13, w01, 1, w14, w34;
    w02, w03, w04, w23, w34, w24;
    w13, w34, 1, (-1 : ℚ), w23, w12;
    w03, w14, 1, (-1 : ℚ), 1, 1]

/-- Star at point 0: only w01, w02, w03, w04 kept. -/
theorem M6b_star0 (a b c d : ℚ) : (M6b a b c d 0 0 0 0 0 0).det = 0 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]

/-- Star at point 1: only w01, w12, w13, w14 kept. -/
theorem M6b_star1 (a b c d : ℚ) : (M6b a 0 0 0 b c d 0 0 0).det = 0 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]

/-- Star at point 2: only w02, w12, w23, w24 kept. -/
theorem M6b_star2 (a b c d : ℚ) : (M6b 0 a 0 0 b 0 0 c d 0).det = 0 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]

/-- Star at point 3: only w03, w13, w23, w34 kept. -/
theorem M6b_star3 (a b c d : ℚ) : (M6b 0 0 a 0 0 b 0 c 0 d).det = 0 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]

/-- Star at point 4: only w04, w14, w24, w34 kept. -/
theorem M6b_star4 (a b c d : ℚ) : (M6b 0 0 0 a 0 0 b 0 c d).det = 0 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]

theorem M6b_pair_w01_w23 : (M6b 1 0 0 0 0 0 0 3 0 0).det = 9 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w01_w24 : (M6b 3 0 0 0 0 0 0 0 1 0).det = (-36) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w01_w34 : (M6b 2 0 0 0 0 0 0 0 0 3).det = (-54) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w02_w13 : (M6b 0 2 0 0 0 3 0 0 0 0).det = (-36) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w02_w14 : (M6b 0 3 0 0 0 0 1 0 0 0).det = 6 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w02_w34 : (M6b 0 3 0 0 0 0 0 0 0 1).det = 9 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w03_w12 : (M6b 0 0 2 0 2 0 0 0 0 0).det = 16 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w03_w14 : (M6b 0 0 3 0 0 0 1 0 0 0).det = (-18) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w03_w24 : (M6b 0 0 1 0 0 0 0 0 3 0).det = (-9) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w04_w12 : (M6b 0 0 0 2 3 0 0 0 0 0).det = (-36) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w04_w13 : (M6b 0 0 0 3 0 2 0 0 0 0).det = (-36) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w04_w23 : (M6b 0 0 0 2 0 0 0 3 0 0).det = 18 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w12_w34 : (M6b 0 0 0 0 1 0 0 0 0 1).det = 2 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w13_w24 : (M6b 0 0 0 0 0 3 0 0 1 0).det = 18 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_pair_w14_w23 : (M6b 0 0 0 0 0 0 3 2 0 0).det = (-72) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w01_w02_w12 : (M6b 1 1 0 0 3 0 0 0 0 0).det = (-6) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w01_w03_w13 : (M6b 1 0 2 0 0 1 0 0 0 0).det = (-4) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w01_w04_w14 : (M6b 2 0 0 2 0 0 3 0 0 0).det = (-24) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w02_w03_w23 : (M6b 0 3 2 0 0 0 0 3 0 0).det = (-54) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w02_w04_w24 : (M6b 0 2 0 2 0 0 0 0 3 0).det = (-12) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w03_w04_w34 : (M6b 0 0 3 2 0 0 0 0 0 1).det = (-12) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/cc43a971266e/sp332/lean/M6b.lean · wm__gh_jkivilin_1941c027_1
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

private theorem wm__gh_jkivilin_1941c027_1 : True := trivial

theorem M6b_tri_w12_w13_w23 : (M6b 0 0 0 0 2 1 0 1 0 0).det = (-6) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w12_w14_w24 : (M6b 0 0 0 0 1 0 2 0 1 0).det = 2 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w13_w14_w34 : (M6b 0 0 0 0 0 2 3 0 0 2).det = (-84) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

theorem M6b_tri_w23_w24_w34 : (M6b 0 0 0 0 0 0 0 3 2 2).det = (-12) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.zero_succAbove, Matrix.det_unique, Fin.default_eq_zero,
    Finset.univ_unique, Finset.sum_singleton, Fin.val_zero, Fin.val_succ, M6b, Matrix.of_apply,
    Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_one, one_mul, neg_zero, sub_zero, zero_sub]
  norm_num

/-- All 30 conditions together: the five star identities and one nonzero
evaluation inside each of the 25 required pair sets. -/
theorem M6b_spec :
    (∀ a b c d : ℚ, (M6b a b c d 0 0 0 0 0 0).det = 0) ∧
    (∀ a b c d : ℚ, (M6b a 0 0 0 b c d 0 0 0).det = 0) ∧
    (∀ a b c d : ℚ, (M6b 0 a 0 0 b 0 0 c d 0).det = 0) ∧
    (∀ a b c d : ℚ, (M6b 0 0 a 0 0 b 0 c 0 d).det = 0) ∧
    (∀ a b c d : ℚ, (M6b 0 0 0 a 0 0 b 0 c d).det = 0) ∧
    (M6b 1 0 0 0 0 0 0 3 0 0).det ≠ 0 ∧
    (M6b 3 0 0 0 0 0 0 0 1 0).det ≠ 0 ∧
    (M6b 2 0 0 0 0 0 0 0 0 3).det ≠ 0 ∧
    (M6b 0 2 0 0 0 3 0 0 0 0).det ≠ 0 ∧
    (M6b 0 3 0 0 0 0 1 0 0 0).det ≠ 0 ∧
    (M6b 0 3 0 0 0 0 0 0 0 1).det ≠ 0 ∧
    (M6b 0 0 2 0 2 0 0 0 0 0).det ≠ 0 ∧
    (M6b 0 0 3 0 0 0 1 0 0 0).det ≠ 0 ∧
    (M6b 0 0 1 0 0 0 0 0 3 0).det ≠ 0 ∧
    (M6b 0 0 0 2 3 0 0 0 0 0).det ≠ 0 ∧
    (M6b 0 0 0 3 0 2 0 0 0 0).det ≠ 0 ∧
    (M6b 0 0 0 2 0 0 0 3 0 0).det ≠ 0 ∧
    (M6b 0 0 0 0 1 0 0 0 0 1).det ≠ 0 ∧
    (M6b 0 0 0 0 0 3 0 0 1 0).det ≠ 0 ∧
    (M6b 0 0 0 0 0 0 3 2 0 0).det ≠ 0 ∧
    (M6b 1 1 0 0 3 0 0 0 0 0).det ≠ 0 ∧
    (M6b 1 0 2 0 0 1 0 0 0 0).det ≠ 0 ∧
    (M6b 2 0 0 2 0 0 3 0 0 0).det ≠ 0 ∧
    (M6b 0 3 2 0 0 0 0 3 0 0).det ≠ 0 ∧
    (M6b 0 2 0 2 0 0 0 0 3 0).det ≠ 0 ∧
    (M6b 0 0 3 2 0 0 0 0 0 1).det ≠ 0 ∧
    (M6b 0 0 0 0 2 1 0 1 0 0).det ≠ 0 ∧
    (M6b 0 0 0 0 1 0 2 0 1 0).det ≠ 0 ∧
    (M6b 0 0 0 0 0 2 3 0 0 2).det ≠ 0 ∧
    (M6b 0 0 0 0 0 0 0 3 2 2).det ≠ 0 := by
  refine ⟨M6b_star0, M6b_star1, M6b_star2, M6b_star3, M6b_star4, by rw [M6b_pair_w01_w23]; norm_num, by rw [M6b_pair_w01_w24]; norm_num, by rw [M6b_pair_w01_w34]; norm_num, by rw [M6b_pair_w02_w13]; norm_num, by rw [M6b_pair_w02_w14]; norm_num, by rw [M6b_pair_w02_w34]; norm_num, by rw [M6b_pair_w03_w12]; norm_num, by rw [M6b_pair_w03_w14]; norm_num, by rw [M6b_pair_w03_w24]; norm_num, by rw [M6b_pair_w04_w12]; norm_num, by rw [M6b_pair_w04_w13]; norm_num, by rw [M6b_pair_w04_w23]; norm_num, by rw [M6b_pair_w12_w34]; norm_num, by rw [M6b_pair_w13_w24]; norm_num, by rw [M6b_pair_w14_w23]; norm_num, by rw [M6b_tri_w01_w02_w12]; norm_num, by rw [M6b_tri_w01_w03_w13]; norm_num, by rw [M6b_tri_w01_w04_w14]; norm_num, by rw [M6b_tri_w02_w03_w23]; norm_num, by rw [M6b_tri_w02_w04_w24]; norm_num, by rw [M6b_tri_w03_w04_w34]; norm_num, by rw [M6b_tri_w12_w13_w23]; norm_num, by rw [M6b_tri_w12_w14_w24]; norm_num, by rw [M6b_tri_w13_w14_w34]; norm_num, by rw [M6b_tri_w23_w24_w34]; norm_num⟩

end SP332

-- End of nexp-cards/rungs/cc43a971266e/sp332/lean/M6b.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_1941c027
