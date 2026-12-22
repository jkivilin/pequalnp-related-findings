import Mathlib

/-
  pathfinding/sp448/lean/GlueSlicesK4.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7a0f616c.
-/

/-!
# The two slices of the glue example: La2 and Lb2 (sp406, Theorem 2)

Setting (sp371 model 2 at weight 2; sp401, sp402, sp406): `n` vertices, `S` a set of `k` of
them. A point is a set `p` of vertices. The free inputs are
`x_j`, `P_j = Thr_2(x - x_j)`, `Q_j = Thr_3(x - x_j)`, `T = Thr_3(x)` and
`U_jl, R_jl, V_jl = Thr_1, Thr_2, Thr_3` of `x` minus `x_j, x_l` (`j < l`).
The target is `1` on a pair iff the pair avoids `S`, and `1` on a triple iff the triple has
at most one element of `S`. Circuits are monotone: AND/OR gates of fan-in 2 over the inputs,
gates shared freely, size = number of gates; two models, `Circ` (straight-line program) and
`Dag` (gate list).

The first part of the file is sp409's `GlueLowerBound.lean` (Theorem 1 of sp406), copied
unchanged except for the namespace, so that this file imports nothing but Mathlib. (Its remark
that the table lemmas are not used refers to Theorem 1; Theorem 2 below uses `P_pair`, `R_pair`
and `Q_triple`.)

New here (sp422), with `S.card = k`:
* `PairCorrectFn`, `TripleCorrectFn`: agreement with the target on pairs only, on triples
  only; `correctFn_iff`: `CorrectFn` is their conjunction.
* A1 `pair_lower_bound`, `pair_lower_bound_dag`: if `2 * k + 2 ≤ n`, a circuit correct on
  pairs has at least `(k + 1) / 2 - 1` gates (`'`-version: `2 * k + 1 ≤ n` suffices).
* A2 `pair_upper_bound` (`pairCircuit`, `pairDag`): for `1 ≤ k` the AND of `R` over a
  matching of `S` (with one `P` if `k` is odd) is correct on pairs with `(k + 1) / 2 - 1`
  gates. `pair_size_exact`(`_dag`): La2 = `(k + 1) / 2 - 1` for `1 ≤ k`, `2 * k + 2 ≤ n`.
* B1 `triple_lower_bound`, `triple_lower_bound_dag`: if `3 ≤ k` and `10 * k ≤ n`, a circuit
  correct on triples has at least `k - 1` gates (`'`-version: `3 * k ≤ n` suffices).
* B2 `triple_upper_bound`: for `3 ≤ k` some circuit correct on triples has at most
  `4 * k - 7` gates; the circuit built (`tripleCircuit`) has `3 * k - 5`.
* `triple_size_bounds`(`_dag`): Lb2 lies in `[k - 1, 4k - 7]` for `3 ≤ k`, `10 * k ≤ n`.
* Pair-step chain (planner's review): `triple_upper_bound_pairstep`(`_dag`): for `3 ≤ k` a
  circuit correct on triples with at most `2k - 4` gates; `..._exact`(`_dag`): exactly
  `2k - 5 + k % 2` gates for `2 ≤ k`. `triple_size_bounds'`(`_dag'`): Lb2 in `[k - 1, 2k - 4]`
  for `3 ≤ k`, `3 * k ≤ n`; `triple_size_bounds_parity`: Lb2 ≤ `2k - 5 + k % 2`.
  `triple_size_exact_three`(`_dag`), `triple_size_exact_four`(`_dag`): Lb2 = 2 at `k = 3`
  (`n ≥ 9`) and Lb2 = 3 at `k = 4` (`n ≥ 12`).
* C `glue_excess`, `glue_excess_exists`, `glue_excess_dag`: for `3 ≤ k` and `k ^ 2 ≤ n`, with
  `g`, `a`, `b` the least sizes for both slices, pairs only, triples only:
  `k.choose 2 - 5 * k ≤ g - a - b` (truncated subtraction on `ℕ`); `glue_excess_arith` is the
  arithmetic step alone.
* `Circ.toDag`, `Circ.toDag_size`, `Circ.toDag_eval`: a straight-line program as a gate list
  with the same size and function (transfers B2 and C to the gate-list model).

New in sp431 (part `sp431` at the end; `PROOF.md` of sp431):
* `triple_lower_bound_k`(`_dag`) (Theorem 1): for `5 ≤ k` and `3 * k ≤ n` a circuit correct on
  triples has at least `k` gates; `triple_size_bounds_k`(`_dag`): Lb2 in `[k, 2k - 5 + k % 2]`.
* `triple_structure_dag`, `triple_structure_four` (Theorem 2 without part (c)): for `4 ≤ k`
  fewer than `k` gates force `k = 4`, `k - 1` gates and `k` read inputs, all `R`/`V` on pairs
  inside `S`, each vertex of `S` in exactly two.
* `triple_size_exact_five`(`_dag`): Lb2 = 5 at `k = 5` (`n ≥ 15`), with the sp424 circuit
  `fiveCircuit`.
* `kraft` (Hansel's count, PROOF.md (H3)) and `Form.lemma_H` (Lemma H for formulas). The
  Theorem 1 chain applies Hansel's count to the gate list directly (`Dag.walk`,
  `Dag.card_side_le`) instead of building the formula `Φ`.
-/

namespace GlueSlices

open Finset

/-! ## Monotone circuits as straight-line programs -/

/-- A monotone circuit over the wires `ι`, as a straight-line program: either stop and
output a wire, or add one gate (AND if `isAnd`, else OR) on two existing wires `l`, `r` and
continue with one more wire available (`none` is the new gate, `some a` an old wire).
Gates may be reused any number of times, so this is the DAG model; its size is the number
of gates. -/
inductive Circ : Type → Type 1
  | out {ι : Type} (a : ι) : Circ ι
  | gate {ι : Type} (isAnd : Bool) (l r : ι) (rest : Circ (Option ι)) : Circ ι

namespace Circ

/-- The value of an AND gate (`isAnd = true`) or an OR gate. -/
def gateVal (isAnd u v : Bool) : Bool := if isAnd then u && v else u || v

/-- Extend an assignment of the wires by the value of the new gate. -/
def extend {ι : Type} (inp : ι → Bool) (b : Bool) : Option ι → Bool
  | none => b
  | some a => inp a

/-- The output of the circuit under an assignment of its input wires. -/
def eval : {ι : Type} → Circ ι → (ι → Bool) → Bool
  | _, .out a, inp => inp a
  | _, .gate isAnd l r rest, inp => rest.eval (extend inp (gateVal isAnd (inp l) (inp r)))

/-- The number of gates. -/
def size : {ι : Type} → Circ ι → ℕ
  | _, .out _ => 0
  | _, .gate _ _ _ rest => rest.size + 1

theorem gateVal_mono {isAnd u v u' v' : Bool} (hu : u = true → u' = true)
    (hv : v = true → v' = true) (h : gateVal isAnd u v = true) :
    gateVal isAnd u' v' = true := by
  cases isAnd <;> cases u <;> cases v <;> simp_all [gateVal]

/-- A circuit with `s` gates reads at most `s + 1` distinct inputs, and its output is a
monotone function of the inputs it reads. `D` is a set of inputs containing the read ones. -/
theorem exists_read_set {ι : Type} (c : Circ ι) :
    ∃ D : Finset ι, D.card ≤ c.size + 1 ∧
      ∀ inp inp' : ι → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
        c.eval inp = true → c.eval inp' = true := by
  classical
  induction c with
  | out a =>
    exact ⟨{a}, by simp [size], fun inp inp' h => by simpa [eval] using h a (by simp)⟩
  | gate isAnd l r rest ih =>
    obtain ⟨D', hcard, hmono⟩ := ih
    by_cases hn : none ∈ D'
    · refine ⟨insert l (insert r (eraseNone D')), ?_, ?_⟩
      · have h1 := card_eraseNone_of_mem hn
        have h2 := card_insert_le l (insert r (eraseNone D'))
        have h3 := card_insert_le r (eraseNone D')
        have h4 : 0 < D'.card := card_pos.mpr ⟨_, hn⟩
        simp only [size]
        omega
      · intro inp inp' h
        simp only [eval]
        apply hmono
        intro o ho
        cases o with
        | none =>
          simp only [extend]
          exact gateVal_mono (h l (by simp)) (h r (by simp))
        | some a =>
          simp only [extend]
          exact h a (by simp [mem_eraseNone, ho])
    · refine ⟨eraseNone D', ?_, ?_⟩
      · have h1 := card_eraseNone_le D'
        simp only [size]
        omega
      · intro inp inp' h
        simp only [eval]
        apply hmono
        intro o ho
        cases o with
        | none => exact absurd ho hn
        | some a =>
          simp only [extend]
          exact h a (mem_eraseNone.mpr ho)

/-- The AND of `acc` and of `f b` for all `b` in the list, as a chain of AND gates. -/
def andChain {ι : Type} : {κ : Type} → (ι → κ) → κ → List ι → Circ κ
  | _, _, acc, [] => .out acc
  | _, f, acc, b :: bs => .gate true acc (f b) (andChain (fun x => some (f x)) none bs)

theorem andChain_size {ι : Type} (bs : List ι) :
    ∀ {κ : Type} (f : ι → κ) (acc : κ), (andChain f acc bs).size = bs.length := by
  induction bs with
  | nil => intro κ f acc; simp [andChain, size]
  | cons b bs ih => intro κ f acc; simp [andChain, size, ih]

theorem andChain_eval {ι : Type} (bs : List ι) :
    ∀ {κ : Type} (f : ι → κ) (acc : κ) (inp : κ → Bool),
      (andChain f acc bs).eval inp = true ↔ (inp acc = true ∧ ∀ b ∈ bs, inp (f b) = true) := by
  induction bs with
  | nil => intro κ f acc inp; simp [andChain, eval]
  | cons b bs ih =>
    intro κ f acc inp
    simp only [andChain, eval]
    rw [ih]
    simp [extend, gateVal, and_assoc]

/-- The AND of all wires of a list (`dflt` if the list is empty). -/
def andAll {ι : Type} (dflt : ι) : List ι → Circ ι
  | [] => .out dflt
  | a :: as => andChain id a as

theorem andAll_size {ι : Type} (dflt : ι) (L : List ι) :
    (andAll dflt L).size = L.length - 1 := by
  cases L with
  | nil => simp [andAll, size]
  | cons a as => simp [andAll, andChain_size]

theorem andAll_eval {ι : Type} (dflt : ι) {L : List ι} (hL : L ≠ []) (inp : ι → Bool) :
    (andAll dflt L).eval inp = true ↔ ∀ a ∈ L, inp a = true := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a as => simp [andAll, andChain_eval]

end Circ

/-! ## The inputs of sp371's model 2 at weight 2 -/

variable {n : ℕ}

/-- The free inputs: `x_j`, `P_j = Thr_2(x - x_j)`, `Q_j = Thr_3(x - x_j)`, `T = Thr_3(x)`,
and `U_jl, R_jl, V_jl = Thr_1, Thr_2, Thr_3` of `x` minus `x_j, x_l`, for `j < l`. -/
inductive Inp (n : ℕ)
  | x (j : Fin n)
  | P (j : Fin n)
  | Q (j : Fin n)
  | T
  | U (j l : Fin n) (h : j < l)
  | R (j l : Fin n) (h : j < l)
  | V (j l : Fin n) (h : j < l)

/-- The threshold function `Thr_t` on a point given as the set of its ones. -/
def thr (t : ℕ) (p : Finset (Fin n)) : Bool := decide (t ≤ p.card)

/-- The value of an input on the point `p` (the set of variables equal to one). -/
def Inp.val : Inp n → Finset (Fin n) → Bool
  | .x j, p => decide (j ∈ p)
  | .P j, p => thr 2 (p \ {j})
  | .Q j, p => thr 3 (p \ {j})
  | .T, p => thr 3 p
  | .U j l _, p => thr 1 (p \ {j, l})
  | .R j l _, p => thr 2 (p \ {j, l})
  | .V j l _, p => thr 3 (p \ {j, l})

/-- The vertices an input mentions. -/
def Inp.verts : Inp n → Finset (Fin n)
  | .x j => {j}
  | .P j => {j}
  | .Q j => {j}
  | .T => ∅
  | .U j l _ => {j, l}
  | .R j l _ => {j, l}
  | .V j l _ => {j, l}

theorem Inp.card_verts_le (a : Inp n) : a.verts.card ≤ 2 := by
  cases a <;> simp [Inp.verts, card_le_two]

/-- A Boolean function of the inputs agrees with the target on the two slices: on a pair it
is `1` iff the pair avoids `S`; on a triple it is `1` iff the triple has at most one element
of `S`. -/
def CorrectFn (S : Finset (Fin n)) (F : (Inp n → Bool) → Bool) : Prop :=
  (∀ p : Finset (Fin n), p.card = 2 →
    (F (fun a => a.val p) = true ↔ Disjoint p S)) ∧
  (∀ p : Finset (Fin n), p.card = 3 →
    (F (fun a => a.val p) = true ↔ (p ∩ S).card ≤ 1))

/-- The circuit agrees with the target on all pairs and all triples. -/
def Correct (S : Finset (Fin n)) (c : Circ (Inp n)) : Prop := CorrectFn S c.eval

/-! ## The table of sp401: the values of the inputs on pairs and on triples

Not used below; these lemmas check the definitions against the table of sp401, Section 1. -/

section Table

variable {q t : Finset (Fin n)}

theorem x_val (j : Fin n) (p : Finset (Fin n)) : (Inp.x j).val p = true ↔ j ∈ p := by
  simp [Inp.val]

theorem card_sdiff_singleton_of_mem {p : Finset (Fin n)} {j : Fin n} (h : j ∈ p) :
    (p \ {j}).card = p.card - 1 := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_1
  rw [sdiff_singleton_eq_erase, card_erase_of_mem h]

private theorem wm__gh_jkivilin_7a0f616c_1 : True := trivial

theorem card_sdiff_singleton_of_notMem {p : Finset (Fin n)} {j : Fin n} (h : j ∉ p) :
    (p \ {j}).card = p.card := by
  rw [sdiff_singleton_eq_erase, erase_eq_of_notMem h]

theorem P_pair (j : Fin n) (hq : q.card = 2) : (Inp.P j).val q = true ↔ j ∉ q := by
  simp only [Inp.val, thr, decide_eq_true_eq]
  by_cases h : j ∈ q
  · rw [card_sdiff_singleton_of_mem h]
    simp only [h, not_true_eq_false, iff_false]
    omega
  · rw [card_sdiff_singleton_of_notMem h]
    simp only [h, not_false_eq_true, iff_true]
    omega

theorem P_triple (j : Fin n) (ht : t.card = 3) : (Inp.P j).val t = true := by
  have h1 := le_card_sdiff {j} t
  simp only [card_singleton] at h1
  simp only [Inp.val, thr, decide_eq_true_eq]
  omega

theorem Q_pair (j : Fin n) (hq : q.card = 2) : (Inp.Q j).val q = false := by
  have h1 := card_le_card (sdiff_subset : q \ {j} ⊆ q)
  simp only [Inp.val, thr, decide_eq_false_iff_not]
  omega

theorem Q_triple (j : Fin n) (ht : t.card = 3) : (Inp.Q j).val t = true ↔ j ∉ t := by
  simp only [Inp.val, thr, decide_eq_true_eq]
  by_cases h : j ∈ t
  · rw [card_sdiff_singleton_of_mem h]
    simp only [h, not_true_eq_false, iff_false]
    omega
  · rw [card_sdiff_singleton_of_notMem h]
    simp only [h, not_false_eq_true, iff_true]
    omega

theorem T_pair (hq : q.card = 2) : (Inp.T : Inp n).val q = false := by
  simp only [Inp.val, thr, decide_eq_false_iff_not]
  omega

theorem T_triple (ht : t.card = 3) : (Inp.T : Inp n).val t = true := by
  simp only [Inp.val, thr, decide_eq_true_eq]
  omega

theorem U_pair {j l : Fin n} (h : j < l) (hq : q.card = 2) :
    (Inp.U j l h).val q = true ↔ q ≠ {j, l} := by
  simp only [Inp.val, thr, decide_eq_true_eq]
  constructor
  · rintro h1 rfl
    simp at h1
  · intro hne
    by_contra hcon
    have h0 : q \ {j, l} = ∅ := card_eq_zero.mp (by omega)
    have hsub : q ⊆ {j, l} := sdiff_eq_empty_iff_subset.mp h0
    exact hne (eq_of_subset_of_card_le hsub (by rw [card_pair h.ne, hq]))

theorem U_triple {j l : Fin n} (h : j < l) (ht : t.card = 3) :
    (Inp.U j l h).val t = true := by
  have h1 := le_card_sdiff {j, l} t
  rw [card_pair h.ne] at h1
  simp only [Inp.val, thr, decide_eq_true_eq]
  omega

theorem R_pair {j l : Fin n} (h : j < l) (hq : q.card = 2) :
    (Inp.R j l h).val q = true ↔ Disjoint q {j, l} := by
  have h1 := card_sdiff_add_card_inter q {j, l}
  simp only [Inp.val, thr, decide_eq_true_eq]
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  omega

theorem R_triple {j l : Fin n} (h : j < l) (ht : t.card = 3) :
    (Inp.R j l h).val t = true ↔ ¬({j, l} ⊆ t) := by
  have h1 := card_sdiff_add_card_inter t {j, l}
  simp only [Inp.val, thr, decide_eq_true_eq]
  constructor
  · intro h2 hsub
    rw [inter_eq_right.mpr hsub, card_pair h.ne] at h1
    omega
  · intro hsub
    by_contra hcon
    apply hsub
    have h3 : t ∩ {j, l} = {j, l} :=
      eq_of_subset_of_card_le inter_subset_right (by rw [card_pair h.ne]; omega)
    exact inter_eq_right.mp h3

theorem V_pair {j l : Fin n} (h : j < l) (hq : q.card = 2) :
    (Inp.V j l h).val q = false := by
  have h1 := card_le_card (sdiff_subset : q \ {j, l} ⊆ q)
  simp only [Inp.val, thr, decide_eq_false_iff_not]
  omega

theorem V_triple {j l : Fin n} (h : j < l) (ht : t.card = 3) :
    (Inp.V j l h).val t = true ↔ Disjoint t {j, l} := by
  have h1 := card_sdiff_add_card_inter t {j, l}
  simp only [Inp.val, thr, decide_eq_true_eq]
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  omega

end Table

/-! ## The lower bound -/

theorem two_le_card_sdiff_pair {b : Finset (Fin n)} (hb : b.card = 3) {j l : Fin n}
    (h : ¬(j ∈ b ∧ l ∈ b)) : 2 ≤ (b \ {j, l}).card := by
  have h1 := card_sdiff_add_card_inter b {j, l}
  have h2 : (b ∩ {j, l}).card ≤ 1 := by
    by_cases hj : j ∈ b
    · have hl : l ∉ b := fun hl => h ⟨hj, hl⟩
      have hsub : b ∩ {j, l} ⊆ {j} := by
        intro z hz
        simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
        rcases hz with ⟨hzb, rfl | rfl⟩
        · rfl
        · exact absurd hzb hl
      simpa using card_le_card hsub
    · have hsub : b ∩ {j, l} ⊆ {l} := by
        intro z hz
        simp only [mem_inter, mem_insert, mem_singleton] at hz ⊢
        rcases hz with ⟨hzb, rfl | rfl⟩
        · exact absurd hzb hj
        · rfl
      simpa using card_le_card hsub
  omega

/-- The separation step of sp406: among the inputs that mention neither `w` nor `w'`, only
`R_il` is `1` on the good pair `{w, w'}` and `0` on the bad triple `{i, l, w}`. -/
theorem Inp.sep {i l w w' : Fin n} (hil : i < l) (hiw : i ≠ w) (hlw : l ≠ w)
    (a : Inp n) (hwa : w ∉ a.verts) (hwa' : w' ∉ a.verts) (hne : a ≠ .R i l hil)
    (hq : a.val {w, w'} = true) : a.val {i, l, w} = true := by
  have hb : ({i, l, w} : Finset (Fin n)).card = 3 :=
    card_eq_three.mpr ⟨i, l, w, hil.ne, hiw, hlw, rfl⟩
  have hq2 : ({w, w'} : Finset (Fin n)).card ≤ 2 := card_le_two
  cases a with
  | x j =>
    simp only [Inp.verts, mem_singleton] at hwa hwa'
    simp only [Inp.val, mem_insert, mem_singleton, decide_eq_true_eq] at hq
    rcases hq with rfl | rfl
    · exact absurd rfl hwa
    · exact absurd rfl hwa'
  | P j =>
    have h1 := le_card_sdiff {j} ({i, l, w} : Finset (Fin n))
    simp only [card_singleton] at h1
    simp only [Inp.val, thr, decide_eq_true_eq]
    omega
  | Q j =>
    have h1 := card_le_card (sdiff_subset : ({w, w'} : Finset (Fin n)) \ {j} ⊆ {w, w'})
    simp only [Inp.val, thr, decide_eq_true_eq] at hq
    omega
  | T =>
    simp only [Inp.val, thr, decide_eq_true_eq] at hq
    omega
  | U j l' h =>
    have h1 := le_card_sdiff {j, l'} ({i, l, w} : Finset (Fin n))
    have h2 : ({j, l'} : Finset (Fin n)).card ≤ 2 := card_le_two
    simp only [Inp.val, thr, decide_eq_true_eq]
    omega
  | V j l' h =>
    have h1 := card_le_card (sdiff_subset : ({w, w'} : Finset (Fin n)) \ {j, l'} ⊆ {w, w'})
    simp only [Inp.val, thr, decide_eq_true_eq] at hq
    omega
  | R j l' h =>
    simp only [Inp.val, thr, decide_eq_true_eq]
    by_contra hcon
    have hmem : j ∈ ({i, l, w} : Finset (Fin n)) ∧ l' ∈ ({i, l, w} : Finset (Fin n)) := by
      by_contra hnot
      exact hcon (two_le_card_sdiff_pair hb hnot)
    simp only [Inp.verts, mem_insert, mem_singleton, not_or] at hwa
    simp only [mem_insert, mem_singleton] at hmem
    obtain ⟨hj, hl'⟩ := hmem
    have hjw : j ≠ w := fun e => hwa.1 e.symm
    have hlw' : l' ≠ w := fun e => hwa.2 e.symm
    have hj' : j = i ∨ j = l := by tauto
    have hl'' : l' = i ∨ l' = l := by tauto
    have hji : j = i := by
      rcases hj' with rfl | rfl
      · rfl
      · rcases hl'' with rfl | rfl
        · exact absurd h (not_lt.mpr hil.le)
        · exact absurd h (lt_irrefl _)
    have hll : l' = l := by
      rcases hl'' with rfl | rfl
      · subst hji
        exact absurd h (lt_irrefl _)
      · rfl
    subst hji
    subst hll
    exact hne rfl

/-- Among the inputs that mention neither `w` nor `w'`, the only one that is `1` on the good
pair `{w, w'}` and `0` on the bad triple `{i, l, w}` is `R_il`. -/
theorem Inp.eq_R_of_sep {i l w w' : Fin n} (hil : i < l) (hiw : i ≠ w) (hlw : l ≠ w)
    (a : Inp n) (hwa : w ∉ a.verts) (hwa' : w' ∉ a.verts)
    (hq : a.val {w, w'} = true) (hb : a.val {i, l, w} = false) : a = .R i l hil := by
  by_contra hne
  rw [Inp.sep hil hiw hlw a hwa hwa' hne hq] at hb
  exact Bool.noConfusion hb

/-- A function that is monotone in the inputs of `D`, is `1` under `inp` and `0` under `inp'`
reads an input of `D` that is `1` under `inp` and `0` under `inp'`. -/
theorem exists_separating_input {ι : Type} {F : (ι → Bool) → Bool} {D : Finset ι}
    (hmono : ∀ inp inp' : ι → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true)
    {inp inp' : ι → Bool} (h1 : F inp = true) (h0 : F inp' = false) :
    ∃ a ∈ D, inp a = true ∧ inp' a = false := by
  by_contra hcon
  push Not at hcon
  have h := hmono inp inp' (fun a ha hi => by simpa using hcon a ha hi) h1
  rw [h0] at h
  exact Bool.noConfusion h

theorem two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h : (m + 1).choose 2 = m + m.choose 2 := by
      rw [show 2 = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    rw [h]
    nlinarith

/-- The counting argument of sp406: a function of the inputs that is correct on both slices
and monotone in a set `D` of at most `s + 1` inputs forces `C(k,2) - 1 ≤ s`, if `n ≥ k ^ 2`. -/
theorem lower_bound_of_read_set {k : ℕ} (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (F : (Inp n → Bool) → Bool) (hc : CorrectFn S F) (s : ℕ)
    (D : Finset (Inp n)) (hD : D.card ≤ s + 1)
    (hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true) : k.choose 2 - 1 ≤ s := by
  classical
  by_contra hlt
  push Not at hlt
  -- the vertices mentioned by the read inputs
  have hMcard : (D.biUnion Inp.verts).card ≤ D.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun a _ => a.card_verts_le)
  have hid := two_mul_choose_two_add k
  have hkk : k * k ≤ n := by simpa [sq] using hn
  have hSM : (S ∪ D.biUnion Inp.verts).card + 2 ≤ n := by
    have h1 := card_union_le S (D.biUnion Inp.verts)
    generalize k * k = kk at hid hkk
    omega
  -- two fresh vertices outside `S`
  have hcompl : 1 < ((S ∪ D.biUnion Inp.verts)ᶜ).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.mp hcompl
  simp only [mem_compl, mem_union, not_or] at hw hw'
  -- every pair of `S` has its input `R` read
  have hR : ∀ (i l : Fin n) (hil : i < l), i ∈ S → l ∈ S → Inp.R i l hil ∈ D := by
    intro i l hil hi hl
    by_contra hnot
    have hiw : i ≠ w := fun h => hw.1 (h ▸ hi)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_2
    have hlw : l ≠ w := fun h => hw.1 (h ▸ hl)
    have hq : F (fun a => a.val {w, w'}) = true := by
      rw [hc.1 _ (card_pair hww), disjoint_left]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hw.1
      · exact hw'.1
    have hb : F (fun a => a.val {i, l, w}) = false := by
      rw [← Bool.not_eq_true]
      rw [hc.2 _ (card_eq_three.mpr ⟨i, l, w, hil.ne, hiw, hlw, rfl⟩)]
      have hsub : ({i, l} : Finset (Fin n)) ⊆ {i, l, w} ∩ S := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        simp only [mem_inter, mem_insert, mem_singleton]
        rcases hz with rfl | rfl
        · exact ⟨Or.inl rfl, hi⟩
        · exact ⟨Or.inr (Or.inl rfl), hl⟩
      have h1 := card_le_card hsub
      rw [card_pair hil.ne] at h1
      omega
    obtain ⟨a, ha, haq, hab⟩ := exists_separating_input hmono hq hb
    have hwa : w ∉ a.verts := fun h => hw.2 (mem_biUnion.mpr ⟨a, ha, h⟩)
    have hwa' : w' ∉ a.verts := fun h => hw'.2 (mem_biUnion.mpr ⟨a, ha, h⟩)
    exact hnot (Inp.eq_R_of_sep hil hiw hlw a hwa hwa' haq hab ▸ ha)
  -- so at least `C(k,2)` inputs are read
  have hsub : S.powersetCard 2 ⊆ D.image Inp.verts := by
    intro e he
    rw [mem_powersetCard] at he
    obtain ⟨i, l, hne, rfl⟩ := card_eq_two.mp he.2
    have hi : i ∈ S := he.1 (by simp)
    have hl : l ∈ S := he.1 (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_image.mpr ⟨_, hR i l h hi hl, rfl⟩
    · exact mem_image.mpr ⟨_, hR l i h hl hi, by simp [Inp.verts, pair_comm]⟩
  have h1 := card_le_card hsub
  rw [card_powersetCard, hS] at h1
  have h2 := h1.trans card_image_le
  omega

/-- **Theorem 1 of sp406, lower bound.** For `n ≥ k ^ 2`, a monotone circuit over the
inputs of model 2 that is correct on all pairs and all triples has at least `C(k,2) - 1`
gates. -/
theorem glue_lower_bound {k : ℕ} (hn : k ^ 2 ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : Circ (Inp n)) (hc : Correct S c) : k.choose 2 - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact lower_bound_of_read_set hn S hS c.eval hc c.size D hD hmono

/-! ## The upper bound: the AND of all `R_il`, `i < l` in `S` -/

theorem exists_lt_pair {e : Finset (Fin n)} (he : e.card = 2) :
    ∃ j l : Fin n, j < l ∧ e = {j, l} := by
  obtain ⟨i, l, hne, rfl⟩ := card_eq_two.mp he
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, l, h, rfl⟩
  · exact ⟨l, i, h, pair_comm i l⟩

/-- The input `R_jl` for the two-element set `e = {j, l}` (`T` if `e` is not a pair). -/
noncomputable def Rof (e : Finset (Fin n)) : Inp n :=
  open Classical in
  if h : ∃ j l : Fin n, j < l ∧ e = {j, l} then
    .R h.choose h.choose_spec.choose h.choose_spec.choose_spec.1
  else .T

private theorem wm__gh_jkivilin_7a0f616c_2 : True := trivial

theorem Rof_spec {e : Finset (Fin n)} (he : e.card = 2) :
    ∃ (j l : Fin n) (h : j < l), e = {j, l} ∧ Rof e = .R j l h := by
  have h := exists_lt_pair he
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2, by simp only [Rof, h, ↓reduceDIte]⟩

theorem Rof_val {e : Finset (Fin n)} (he : e.card = 2) (p : Finset (Fin n)) :
    (Rof e).val p = true ↔ 2 ≤ (p \ e).card := by
  obtain ⟨j, l, h, rfl, hR⟩ := Rof_spec he
  rw [hR]
  simp [Inp.val, thr]

/-- The AND of the inputs `R_il` over all pairs `i < l` of `S`. -/
noncomputable def glueCircuit (S : Finset (Fin n)) : Circ (Inp n) :=
  Circ.andAll .T ((S.powersetCard 2).toList.map Rof)

theorem glueCircuit_size (S : Finset (Fin n)) :
    (glueCircuit S).size = S.card.choose 2 - 1 := by
  simp [glueCircuit, Circ.andAll_size, card_powersetCard]

theorem pairInputs_ne_nil {S : Finset (Fin n)} (hk : 2 ≤ S.card) :
    (S.powersetCard 2).toList.map Rof ≠ [] := by
  intro h
  have h1 := congrArg List.length h
  simp only [List.length_map, length_toList, card_powersetCard, List.length_nil] at h1
  exact (Nat.choose_pos hk).ne' h1

theorem forall_pairInputs (S p : Finset (Fin n)) :
    (∀ a ∈ (S.powersetCard 2).toList.map Rof, a.val p = true) ↔
      ∀ e : Finset (Fin n), e ⊆ S → e.card = 2 → 2 ≤ (p \ e).card := by
  constructor
  · intro h e heS he
    rw [← Rof_val he]
    exact h _ (List.mem_map.mpr ⟨e, mem_toList.mpr (mem_powersetCard.mpr ⟨heS, he⟩), rfl⟩)
  · intro h a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    rw [mem_toList, mem_powersetCard] at he
    rw [Rof_val he.2]
    exact h e he.1 he.2

theorem glueCircuit_eval {S : Finset (Fin n)} (hk : 2 ≤ S.card) (p : Finset (Fin n)) :
    (glueCircuit S).eval (fun a => a.val p) = true ↔
      ∀ e : Finset (Fin n), e ⊆ S → e.card = 2 → 2 ≤ (p \ e).card := by
  rw [glueCircuit, Circ.andAll_eval _ (pairInputs_ne_nil hk)]
  exact forall_pairInputs S p

theorem pair_condition {S : Finset (Fin n)} (hk : 2 ≤ S.card) {p : Finset (Fin n)}
    (hp : p.card = 2) :
    (∀ e : Finset (Fin n), e ⊆ S → e.card = 2 → 2 ≤ (p \ e).card) ↔ Disjoint p S := by
  constructor
  · intro h
    rw [disjoint_left]
    intro v hvp hvS
    obtain ⟨u, huS, huv⟩ := exists_mem_ne (show 1 < S.card by omega) v
    have hsub : ({v, u} : Finset (Fin n)) ⊆ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvS
      · exact huS
    have h1 := h {v, u} hsub (card_pair (Ne.symm huv))
    have hsub2 : p \ {v, u} ⊆ p.erase v := by
      intro z hz
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hz
      exact mem_erase.mpr ⟨hz.2.1, hz.1⟩
    have h2 := card_le_card hsub2
    rw [card_erase_of_mem hvp] at h2
    omega
  · intro h e heS _
    rw [(disjoint_of_subset_right heS h).sdiff_eq_left]
    omega

theorem triple_condition {S : Finset (Fin n)} {p : Finset (Fin n)} (hp : p.card = 3) :
    (∀ e : Finset (Fin n), e ⊆ S → e.card = 2 → 2 ≤ (p \ e).card) ↔ (p ∩ S).card ≤ 1 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hcon
    rw [mem_inter] at hu hv
    have hsubS : ({u, v} : Finset (Fin n)) ⊆ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu.2
      · exact hv.2
    have hsubp : ({u, v} : Finset (Fin n)) ⊆ p := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu.1
      · exact hv.1
    have h1 := h {u, v} hsubS (card_pair huv)
    have h2 := card_sdiff_add_card_inter p {u, v}
    rw [inter_eq_right.mpr hsubp, card_pair huv] at h2
    omega
  · intro h e heS _
    have h1 := card_sdiff_add_card_inter p e
    have h2 := card_le_card (inter_subset_inter_left heS : p ∩ e ⊆ p ∩ S)
    omega

/-- **Theorem 1 of sp406, upper bound.** For `k ≥ 2` the AND of all `R_il` is correct on
both slices. -/
theorem glueCircuit_correct {S : Finset (Fin n)} (hk : 2 ≤ S.card) :
    Correct S (glueCircuit S) :=
  ⟨fun _ hp => (glueCircuit_eval hk _).trans (pair_condition hk hp),
   fun _ hp => (glueCircuit_eval hk _).trans (triple_condition hp)⟩

/-- **Theorem 1 of sp406.** For `k ≥ 2` and `n ≥ k ^ 2`, the least number of gates of a
monotone circuit over the inputs of model 2 that is correct on all pairs and all triples
is exactly `C(k,2) - 1`. -/
theorem glue_size_exact {k : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), Correct S c ∧ c.size = s} (k.choose 2 - 1) := by
  constructor
  · exact ⟨glueCircuit S, glueCircuit_correct (by omega), by rw [glueCircuit_size, hS]⟩
  · rintro s ⟨c, hc, rfl⟩
    exact glue_lower_bound hn S hS c hc

/-! ## The same theorem in the gate-list model -/

/-- A monotone circuit as a list of gates `0, …, size - 1`. Gate `g` is an AND (if
`isAnd g`) or an OR of its two in-wires `left g` and `right g`; a wire is an input
(`Sum.inl a`) or an earlier gate (`Sum.inr j` with `j < g`). The output `out` is any wire. -/
structure Dag (ι : Type) where
  size : ℕ
  isAnd : Fin size → Bool
  left : (g : Fin size) → ι ⊕ Fin g.val
  right : (g : Fin size) → ι ⊕ Fin g.val
  out : ι ⊕ Fin size

namespace Dag

variable {ι : Type}

/-- The value of gate `g` under an assignment of the inputs (`false` if there is no gate
`g`). -/
def gateValue (c : Dag ι) (inp : ι → Bool) (g : ℕ) : Bool :=
  if h : g < c.size then
    Circ.gateVal (c.isAnd ⟨g, h⟩)
      (match c.left ⟨g, h⟩ with
        | .inl a => inp a
        | .inr j => gateValue c inp j.val)
      (match c.right ⟨g, h⟩ with
        | .inl a => inp a
        | .inr j => gateValue c inp j.val)
  else false
termination_by g
decreasing_by
  all_goals exact j.isLt

/-- A wire among the inputs and the first `m` gates, with the gate index as a number. -/
def lift {m : ℕ} : ι ⊕ Fin m → ι ⊕ ℕ
  | .inl a => .inl a
  | .inr j => .inr j.val

/-- The value of a wire. -/
def wireValue (c : Dag ι) (inp : ι → Bool) : ι ⊕ ℕ → Bool
  | .inl a => inp a
  | .inr j => c.gateValue inp j

/-- The output of the circuit under an assignment of the inputs. -/
def eval (c : Dag ι) (inp : ι → Bool) : Bool := c.wireValue inp (lift c.out)

theorem gateValue_eq (c : Dag ι) (inp : ι → Bool) {g : ℕ} (h : g < c.size) :
    c.gateValue inp g = Circ.gateVal (c.isAnd ⟨g, h⟩)
      (c.wireValue inp (lift (c.left ⟨g, h⟩))) (c.wireValue inp (lift (c.right ⟨g, h⟩))) := by
  rw [gateValue]
  simp only [h, ↓reduceDIte]
  congr 1
  · cases c.left ⟨g, h⟩ <;> rfl
  · cases c.right ⟨g, h⟩ <;> rfl

theorem lt_of_inr_eq_lift {m j : ℕ} {w : ι ⊕ Fin m} (h : Sum.inr j = lift w) : j < m := by
  cases w with
  | inl a => simp [lift] at h
  | inr i =>
    simp only [lift, Sum.inr.injEq] at h
    exact h ▸ i.isLt

/-- Cutting the circuit below gate `m`: the values of any set `D` of wires among the inputs
and the first `m` gates are monotone functions of at most `D.card + m` inputs. -/
theorem exists_cut (c : Dag ι) : ∀ m : ℕ, m ≤ c.size → ∀ D : Finset (ι ⊕ ℕ),
    (∀ j : ℕ, Sum.inr j ∈ D → j < m) →
    ∃ D0 : Finset ι, D0.card ≤ D.card + m ∧
      ∀ inp inp' : ι → Bool, (∀ a ∈ D0, inp a = true → inp' a = true) →
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_3
        ∀ w ∈ D, c.wireValue inp w = true → c.wireValue inp' w = true := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ D hD
    refine ⟨D.toLeft, by have := D.card_toLeft_le; omega, ?_⟩
    intro inp inp' h w hw
    cases w with
    | inl a => exact h a (mem_toLeft.mpr hw)
    | inr j => exact absurd (hD j hw) (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm D hD
    by_cases hmem : Sum.inr m ∈ D
    · have hlt : m < c.size := hm
      have hbound : ∀ j : ℕ, Sum.inr j ∈ insert (lift (c.left ⟨m, hlt⟩))
          (insert (lift (c.right ⟨m, hlt⟩)) (D.erase (Sum.inr m))) → j < m := by
        intro j hj
        simp only [mem_insert, mem_erase] at hj
        rcases hj with hj | hj | ⟨hne, hj⟩
        · exact lt_of_inr_eq_lift hj
        · exact lt_of_inr_eq_lift hj
        · have h1 := hD j hj
          have h2 : j ≠ m := fun e => hne (by rw [e])
          omega
      obtain ⟨D0, hcard, hmono⟩ := ih (by omega) _ hbound
      refine ⟨D0, ?_, ?_⟩
      · have h1 := card_insert_le (lift (c.left ⟨m, hlt⟩))
          (insert (lift (c.right ⟨m, hlt⟩)) (D.erase (Sum.inr m)))
        have h2 := card_insert_le (lift (c.right ⟨m, hlt⟩)) (D.erase (Sum.inr m))
        have h3 := card_erase_of_mem hmem
        have h4 : 0 < D.card := card_pos.mpr ⟨_, hmem⟩
        omega
      · intro inp inp' h w hw
        by_cases hwm : w = Sum.inr m
        · subst hwm
          simp only [wireValue]
          rw [gateValue_eq c inp hlt, gateValue_eq c inp' hlt]
          exact Circ.gateVal_mono (hmono inp inp' h _ (by simp))
            (hmono inp inp' h _ (by simp))
        · exact hmono inp inp' h w (by simp [hwm, hw])
    · have hbound : ∀ j : ℕ, Sum.inr j ∈ D → j < m := by
        intro j hj
        have h1 := hD j hj
        have h2 : j ≠ m := fun e => hmem (e ▸ hj)
        omega
      obtain ⟨D0, hcard, hmono⟩ := ih (by omega) D hbound
      exact ⟨D0, by omega, hmono⟩

/-- A circuit with `s` gates reads at most `s + 1` distinct inputs, and its output is a
monotone function of the inputs it reads. -/
theorem exists_read_set (c : Dag ι) :
    ∃ D : Finset ι, D.card ≤ c.size + 1 ∧
      ∀ inp inp' : ι → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
        c.eval inp = true → c.eval inp' = true := by
  classical
  obtain ⟨D, hcard, hmono⟩ := c.exists_cut c.size le_rfl {lift c.out}
    (fun j hj => lt_of_inr_eq_lift (mem_singleton.mp hj))
  refine ⟨D, ?_, fun inp inp' h => hmono inp inp' h _ (mem_singleton_self _)⟩
  rw [card_singleton] at hcard
  omega

/-- The AND of the inputs `v 0, …, v m` as a chain of `m` AND gates. -/
def andChain {m : ℕ} (v : Fin (m + 1) → ι) : Dag ι where
  size := m
  isAnd := fun _ => true
  left := fun g => if h : g.val = 0 then .inl (v 0) else .inr ⟨g.val - 1, by omega⟩
  right := fun g => .inl (v ⟨g.val + 1, Nat.succ_lt_succ g.isLt⟩)
  out := if h : m = 0 then .inl (v 0) else .inr ⟨m - 1, by omega⟩

private theorem wm__gh_jkivilin_7a0f616c_3 : True := trivial

theorem forall_le_zero {m : ℕ} (P : Fin (m + 1) → Prop) :
    (∀ i : Fin (m + 1), i.val ≤ 0 → P i) ↔ P 0 := by
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h i hi
    have hi0 : i = 0 := Fin.ext (by simpa using hi)
    rw [hi0]
    exact h

theorem forall_le_succ {m : ℕ} (P : Fin (m + 1) → Prop) (j : ℕ) (hj : j + 1 < m + 1) :
    (∀ i : Fin (m + 1), i.val ≤ j + 1 → P i) ↔
      (∀ i : Fin (m + 1), i.val ≤ j → P i) ∧ P ⟨j + 1, hj⟩ := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h ⟨j + 1, hj⟩ (le_refl _)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases e : i.val = j + 1
    · have hi' : i = ⟨j + 1, hj⟩ := Fin.ext e
      rw [hi']
      exact h2
    · exact h1 i (by omega)

theorem andChain_gateValue {m : ℕ} (v : Fin (m + 1) → ι) (inp : ι → Bool) :
    ∀ g : ℕ, g < m → ((andChain v).gateValue inp g = true ↔
      ∀ i : Fin (m + 1), i.val ≤ g + 1 → inp (v i) = true) := by
  intro g
  induction g with
  | zero =>
    intro h
    rw [gateValue_eq _ _ (show 0 < (andChain v).size from h),
      forall_le_succ _ 0 (by omega), forall_le_zero]
    simp [andChain, lift, wireValue, Circ.gateVal]
  | succ g ih =>
    intro h
    rw [gateValue_eq _ _ (show g + 1 < (andChain v).size from h),
      forall_le_succ _ (g + 1) (by omega), ← ih (by omega)]
    simp [andChain, lift, wireValue, Circ.gateVal]

theorem andChain_eval {m : ℕ} (v : Fin (m + 1) → ι) (inp : ι → Bool) :
    (andChain v).eval inp = true ↔ ∀ i : Fin (m + 1), inp (v i) = true := by
  by_cases hm : m = 0
  · subst hm
    simp [eval, andChain, lift, wireValue]
  · have hout : (andChain v).eval inp = (andChain v).gateValue inp (m - 1) := by
      simp [eval, andChain, lift, wireValue, hm]
    rw [hout, andChain_gateValue v inp (m - 1) (by omega)]
    constructor
    · intro h i
      exact h i (by have := i.isLt; omega)
    · intro h i _
      exact h i

theorem forall_getD {L : List ι} {m : ℕ} (hL : L.length = m + 1) (d : ι) (P : ι → Prop) :
    (∀ i : Fin (m + 1), P (L.getD i.val d)) ↔ ∀ a ∈ L, P a := by
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have h1 := h ⟨i, by omega⟩
    rwa [List.getD_eq_getElem (l := L) (d := d) hi] at h1
  · intro h i
    have hi : i.val < L.length := by have := i.isLt; omega
    rw [List.getD_eq_getElem (l := L) (d := d) hi]
    exact h _ (List.getElem_mem hi)

end Dag

/-- The gate-list circuit agrees with the target on all pairs and all triples. -/
def DagCorrect (S : Finset (Fin n)) (c : Dag (Inp n)) : Prop := CorrectFn S c.eval

/-- **Theorem 1 of sp406, lower bound, gate-list model.** -/
theorem glue_lower_bound_dag {k : ℕ} (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : DagCorrect S c) :
    k.choose 2 - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact lower_bound_of_read_set hn S hS c.eval hc c.size D hD hmono

/-- The AND of the inputs `R_il` over all pairs `i < l` of `S`, as a gate list. -/
noncomputable def glueDag (S : Finset (Fin n)) : Dag (Inp n) :=
  Dag.andChain (m := (S.powersetCard 2).card - 1)
    (fun i => ((S.powersetCard 2).toList.map Rof).getD i.val .T)

theorem glueDag_size (S : Finset (Fin n)) : (glueDag S).size = S.card.choose 2 - 1 := by
  simp [glueDag, Dag.andChain, card_powersetCard]

theorem glueDag_eval {S : Finset (Fin n)} (hk : 2 ≤ S.card) (p : Finset (Fin n)) :
    (glueDag S).eval (fun a => a.val p) = true ↔
      ∀ e : Finset (Fin n), e ⊆ S → e.card = 2 → 2 ≤ (p \ e).card := by
  have hlen : ((S.powersetCard 2).toList.map Rof).length = (S.powersetCard 2).card - 1 + 1 := by
    have h1 := Nat.choose_pos hk
    simp only [List.length_map, length_toList, card_powersetCard]
    omega
  rw [glueDag, Dag.andChain_eval,
    Dag.forall_getD hlen Inp.T (fun a => a.val p = true)]
  exact forall_pairInputs S p

/-- **Theorem 1 of sp406, upper bound, gate-list model.** -/
theorem glueDag_correct {S : Finset (Fin n)} (hk : 2 ≤ S.card) : DagCorrect S (glueDag S) :=
  ⟨fun _ hp => (glueDag_eval hk _).trans (pair_condition hk hp),
   fun _ hp => (glueDag_eval hk _).trans (triple_condition hp)⟩

/-- **Theorem 1 of sp406, gate-list model.** For `k ≥ 2` and `n ≥ k ^ 2`, the least number
of gates of a monotone circuit over the inputs of model 2 that is correct on all pairs and
all triples is exactly `C(k,2) - 1`. -/
theorem glue_size_exact_dag {k : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    IsLeast {s : ℕ | ∃ c : Dag (Inp n), DagCorrect S c ∧ c.size = s} (k.choose 2 - 1) := by
  constructor
  · exact ⟨glueDag S, glueDag_correct (by omega), by rw [glueDag_size, hS]⟩
  · rintro s ⟨c, hc, rfl⟩
    exact glue_lower_bound_dag hn S hS c hc


/-! ## The two slices separately (sp406, Theorem 2) -/

/-- The function agrees with the target on all pairs: `1` iff the pair avoids `S`. -/
def PairCorrectFn (S : Finset (Fin n)) (F : (Inp n → Bool) → Bool) : Prop :=
  ∀ p : Finset (Fin n), p.card = 2 → (F (fun a => a.val p) = true ↔ Disjoint p S)

/-- The function agrees with the target on all triples: `1` iff the triple has at most one
element of `S`. -/
def TripleCorrectFn (S : Finset (Fin n)) (F : (Inp n → Bool) → Bool) : Prop :=
  ∀ p : Finset (Fin n), p.card = 3 → (F (fun a => a.val p) = true ↔ (p ∩ S).card ≤ 1)

theorem correctFn_iff (S : Finset (Fin n)) (F : (Inp n → Bool) → Bool) :
    CorrectFn S F ↔ PairCorrectFn S F ∧ TripleCorrectFn S F := Iff.rfl

/-! ### Symmetry of the inputs -/

theorem card_sdiff_congr {p p' E : Finset (Fin n)} (hc : p.card = p'.card)
    (hi : p ∩ E = p' ∩ E) : (p \ E).card = (p' \ E).card := by
  have h1 := card_sdiff_add_card_inter p E
  have h2 := card_sdiff_add_card_inter p' E
  rw [hi] at h1
  omega

/-- An input sees a point only through its size and the vertices of the input in it. -/
theorem Inp.val_congr (a : Inp n) {p p' : Finset (Fin n)} (hc : p.card = p'.card)
    (hi : p ∩ a.verts = p' ∩ a.verts) : a.val p = a.val p' := by
  cases a with
  | x j =>
    simp only [Inp.verts] at hi
    have hj : j ∈ p ↔ j ∈ p' := by
      constructor
      · intro h
        have h1 : j ∈ p ∩ {j} := mem_inter.mpr ⟨h, mem_singleton_self j⟩
        rw [hi] at h1
        exact (mem_inter.mp h1).1
      · intro h
        have h1 : j ∈ p' ∩ {j} := mem_inter.mpr ⟨h, mem_singleton_self j⟩
        rw [← hi] at h1
        exact (mem_inter.mp h1).1
    simp only [Inp.val, hj]
  | P j =>
    simp only [Inp.verts] at hi
    simp only [Inp.val, thr, card_sdiff_congr hc hi]
  | Q j =>
    simp only [Inp.verts] at hi
    simp only [Inp.val, thr, card_sdiff_congr hc hi]
  | T => simp only [Inp.val, thr, hc]
  | U j l h =>
    simp only [Inp.verts] at hi
    simp only [Inp.val, thr, card_sdiff_congr hc hi]
  | R j l h =>
    simp only [Inp.verts] at hi
    simp only [Inp.val, thr, card_sdiff_congr hc hi]
  | V j l h =>
    simp only [Inp.verts] at hi
    simp only [Inp.val, thr, card_sdiff_congr hc hi]

/-- An input mentioning two vertices sees a point only through the number of its other
vertices. -/
theorem Inp.val_congr_two (a : Inp n) (h2 : a.verts.card = 2) {p p' : Finset (Fin n)}
    (hc : (p \ a.verts).card = (p' \ a.verts).card) : a.val p = a.val p' := by
  cases a with
  | x j => simp [Inp.verts] at h2
  | P j => simp [Inp.verts] at h2
  | Q j => simp [Inp.verts] at h2
  | T => simp [Inp.verts] at h2
  | U j l h =>
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_4
    simp only [Inp.verts] at hc
    simp only [Inp.val, thr, hc]
  | R j l h =>
    simp only [Inp.verts] at hc
    simp only [Inp.val, thr, hc]
  | V j l h =>
    simp only [Inp.verts] at hc
    simp only [Inp.val, thr, hc]

private theorem wm__gh_jkivilin_7a0f616c_4 : True := trivial

theorem inter_eq_inter_of {p p' E : Finset (Fin n)} (h : ∀ x ∈ E, (x ∈ p ↔ x ∈ p')) :
    p ∩ E = p' ∩ E := by
  ext x
  simp only [mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h x h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h x h2).2 h1, h2⟩

/-! ### The separation steps -/

/-- La2, lower bound (sp406): an input that mentions neither `w` nor `w'`, is `1` on the good
pair `{w, w'}` and `0` on the bad pair `{i, w}` mentions `i` (it is `P_i` or some `R_il`). -/
theorem Inp.mem_verts_of_sep_pair {a : Inp n} {i w w' : Fin n} (hiw : i ≠ w) (hww : w ≠ w')
    (hw : w ∉ a.verts) (hw' : w' ∉ a.verts)
    (hq : a.val {w, w'} = true) (hb : a.val {i, w} = false) : i ∈ a.verts := by
  by_contra hi
  have h := a.val_congr (p := {w, w'}) (p' := {i, w}) (by rw [card_pair hww, card_pair hiw])
    (inter_eq_inter_of fun x hx => by
      have h1 : x ≠ w := fun e => hw (e ▸ hx)
      have h2 : x ≠ w' := fun e => hw' (e ▸ hx)
      have h3 : x ≠ i := fun e => hi (e ▸ hx)
      simp [h1, h2, h3])
  rw [hq, hb] at h
  exact Bool.noConfusion h

/-- Lb2, lower bound (sp406): an input that mentions neither `w` nor `w'`, is `1` on the good
triple `{i, w, w'}` and `0` on the bad triple `{i, v, w}` mentions `v` (it is `Q_v`, `R_iv` or
some `V_vl` with `l ≠ i`). -/
theorem Inp.mem_verts_of_sep_triple {a : Inp n} {i v w w' : Fin n} (hiv : i ≠ v)
    (hiw : i ≠ w) (hiw' : i ≠ w') (hvw : v ≠ w) (hww : w ≠ w')
    (hw : w ∉ a.verts) (hw' : w' ∉ a.verts)
    (hg : a.val {i, w, w'} = true) (hb : a.val {i, v, w} = false) : v ∈ a.verts := by
  by_contra hv
  have h := a.val_congr (p := {i, w, w'}) (p' := {i, v, w})
    (by rw [card_eq_three.mpr ⟨i, w, w', hiw, hiw', hww, rfl⟩,
      card_eq_three.mpr ⟨i, v, w, hiv, hiw, hvw, rfl⟩])
    (inter_eq_inter_of fun x hx => by
      have h1 : x ≠ w := fun e => hw (e ▸ hx)
      have h2 : x ≠ w' := fun e => hw' (e ▸ hx)
      have h3 : x ≠ v := fun e => hv (e ▸ hx)
      simp [h1, h2, h3])
  rw [hg, hb] at h
  exact Bool.noConfusion h

/-- Lb2, lower bound (sp406): an input that mentions neither `w` nor `w'` and separates both
`(i, v)` and `(i', v)` with `i ≠ i'` does not mention `i` (a single `R_iv` separates only
`(i, v)`; a `V_vl` separates `(i, v)` only for `i ≠ l`). -/
theorem Inp.not_mem_verts_of_sep_triple_two {a : Inp n} {i i' v w w' : Fin n}
    (hii : i ≠ i') (hiv : i ≠ v) (hi'v : i' ≠ v) (hiw : i ≠ w) (hiw' : i ≠ w')
    (hi'w : i' ≠ w) (hvw : v ≠ w) (hvw' : v ≠ w') (hww : w ≠ w')
    (hw : w ∉ a.verts) (hw' : w' ∉ a.verts)
    (hg : a.val {i, w, w'} = true) (hb : a.val {i, v, w} = false)
    (hb' : a.val {i', v, w} = false) : i ∉ a.verts := by
  intro hi
  have hv := Inp.mem_verts_of_sep_triple hiv hiw hiw' hvw hww hw hw' hg hb
  have hE : a.verts = {i, v} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hv
    · rw [card_pair hiv]
      exact a.card_verts_le
  have e1 : ({i', v, w} : Finset (Fin n)) \ {i, v} = {i', w} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact Or.inl h
      · exact absurd (Or.inr h) hn
      · exact Or.inr h
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩
        rintro (h | h)
        · exact hii h.symm
        · exact hi'v h
      · refine ⟨Or.inr (Or.inr rfl), ?_⟩
        rintro (h | h)
        · exact hiw h.symm
        · exact hvw h.symm
  have e2 : ({i, w, w'} : Finset (Fin n)) \ {i, v} = {w, w'} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact absurd (Or.inl h) hn
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro (h | h)
        · exact hiw h.symm
        · exact hvw h.symm
      · refine ⟨Or.inr (Or.inr rfl), ?_⟩
        rintro (h | h)
        · exact hiw' h.symm
        · exact hvw' h.symm
  have h := a.val_congr_two (by rw [hE, card_pair hiv]) (p := {i', v, w}) (p' := {i, w, w'})
    (by rw [hE, e1, e2, card_pair hi'w, card_pair hww])
  rw [hb', hg] at h
  exact Bool.noConfusion h

/-! ### The counting step of Lb2 -/

/-- The counting step of sp406 (Lb2, corrected version): if every `v ∈ S` lies in some `E a`,
`a ∈ D`, with `E a ∩ S = {v}`, or in `E a` for two different `a ∈ D`, and every `E a` has at
most two elements, then `|S| ≤ |D|`. Each `a` gives weight `2 / |E a ∩ S|` to every element
of `E a ∩ S` (at most `2` in all), and every `v ∈ S` receives at least `2`. -/
theorem card_le_of_cover {α β : Type} [DecidableEq β] (S : Finset β) (D : Finset α)
    (E : α → Finset β) (hE : ∀ a, (E a).card ≤ 2)
    (hcov : ∀ v ∈ S, (∃ a ∈ D, v ∈ E a ∧ (E a ∩ S).card = 1) ∨
      (∃ a₁ ∈ D, ∃ a₂ ∈ D, a₁ ≠ a₂ ∧ v ∈ E a₁ ∧ v ∈ E a₂)) :
    S.card ≤ D.card := by
  classical
  let f : α → β → ℕ := fun a v => if v ∈ E a then 2 / (E a ∩ S).card else 0
  have hlow : ∀ v ∈ S, 2 ≤ ∑ a ∈ D, f a v := by
    intro v hv
    rcases hcov v hv with ⟨a, ha, hva, h1⟩ | ⟨a₁, ha₁, a₂, ha₂, hne, hv₁, hv₂⟩
    · have h2 : f a v = 2 := by simp [f, hva, h1]
      calc 2 = f a v := h2.symm
        _ ≤ ∑ a ∈ D, f a v :=
          single_le_sum (f := fun a => f a v) (fun _ _ => Nat.zero_le _) ha
    · have hge : ∀ a, v ∈ E a → 1 ≤ f a v := by
        intro a hva
        have hc1 : 1 ≤ (E a ∩ S).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hva, hv⟩⟩
        have hc2 : (E a ∩ S).card ≤ 2 := (card_le_card inter_subset_left).trans (hE a)
        have hc : (E a ∩ S).card = 1 ∨ (E a ∩ S).card = 2 := by omega
        simp only [f, hva, ↓reduceIte]
        rcases hc with hc | hc <;> simp [hc]
      have hsub : ({a₁, a₂} : Finset α) ⊆ D := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha₁
        · exact ha₂
      have h1 : f a₁ v + f a₂ v ≤ ∑ a ∈ D, f a v :=
        calc f a₁ v + f a₂ v = ∑ a ∈ {a₁, a₂}, f a v :=
              (sum_pair (f := fun a => f a v) hne).symm
          _ ≤ ∑ a ∈ D, f a v := sum_le_sum_of_subset (f := fun a => f a v) hsub
      have h2 := hge a₁ hv₁
      have h3 := hge a₂ hv₂
      omega
  have hup : ∀ a ∈ D, ∑ v ∈ S, f a v ≤ 2 := by
    intro a _
    have h1 : ∑ v ∈ S, f a v = (S ∩ E a).card * (2 / (E a ∩ S).card) := by
      simp only [f]
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
    rw [h1, inter_comm]
    exact Nat.mul_div_le 2 _
  have h1 : ∑ _v ∈ S, 2 ≤ ∑ v ∈ S, ∑ a ∈ D, f a v := sum_le_sum hlow
  rw [sum_comm] at h1
  have h2 : ∑ a ∈ D, ∑ v ∈ S, f a v ≤ ∑ _a ∈ D, 2 := sum_le_sum hup
  simp only [sum_const, smul_eq_mul] at h1 h2
  omega

/-! ### The lower bounds (A1, B1) -/

/-- La2, lower bound (sp406), for a function monotone in a set `D` of at most `s + 1`
inputs. -/
theorem pair_lower_bound_of_read_set {k : ℕ} (hn : 2 * k + 1 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (F : (Inp n → Bool) → Bool) (hc : PairCorrectFn S F) (s : ℕ)
    (D : Finset (Inp n)) (hD : D.card ≤ s + 1)
    (hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true) : (k + 1) / 2 - 1 ≤ s := by
  classical
  by_contra hlt
  push Not at hlt
  have hMcard : (D.biUnion Inp.verts).card ≤ D.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun a _ => a.card_verts_le)
  have hSM : (S ∪ D.biUnion Inp.verts).card + 2 ≤ n := by
    have h1 := card_union_le S (D.biUnion Inp.verts)
    omega
  have hcompl : 1 < ((S ∪ D.biUnion Inp.verts)ᶜ).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.mp hcompl
  simp only [mem_compl, mem_union, not_or] at hw hw'
  have hwD : ∀ a ∈ D, w ∉ a.verts := fun a ha h => hw.2 (mem_biUnion.mpr ⟨a, ha, h⟩)
  have hw'D : ∀ a ∈ D, w' ∉ a.verts := fun a ha h => hw'.2 (mem_biUnion.mpr ⟨a, ha, h⟩)
  -- every vertex of `S` is mentioned by a read input
  have hcov : S ⊆ D.biUnion Inp.verts := by
    intro i hi
    have hiw : i ≠ w := fun h => hw.1 (h ▸ hi)
    have hq : F (fun a => a.val {w, w'}) = true := by
      rw [hc _ (card_pair hww), disjoint_left]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hw.1
      · exact hw'.1
    have hb : F (fun a => a.val {i, w}) = false := by
      rw [← Bool.not_eq_true, hc _ (card_pair hiw), disjoint_left]
      intro h
      exact h (mem_insert_self i {w}) hi
    obtain ⟨a, ha, haq, hab⟩ := exists_separating_input hmono hq hb
    exact mem_biUnion.mpr
      ⟨a, ha, Inp.mem_verts_of_sep_pair hiw hww (hwD a ha) (hw'D a ha) haq hab⟩
  have h1 := card_le_card hcov
  omega

/-- Lb2, lower bound (sp406, with the hypothesis `s ≤ k - 2` refuted), for a function
monotone in a set `D` of at most `s + 1` inputs. -/
theorem triple_lower_bound_of_read_set {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n)
    (S : Finset (Fin n)) (hS : S.card = k) (F : (Inp n → Bool) → Bool)
    (hc : TripleCorrectFn S F) (s : ℕ) (D : Finset (Inp n)) (hD : D.card ≤ s + 1)
    (hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true) : k - 1 ≤ s := by
  classical
  by_contra hlt
  push Not at hlt
  have hMcard : (D.biUnion Inp.verts).card ≤ D.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun a _ => a.card_verts_le)
  have hSM : (S ∪ D.biUnion Inp.verts).card + 2 ≤ n := by
    have h1 := card_union_le S (D.biUnion Inp.verts)
    omega
  have hcompl : 1 < ((S ∪ D.biUnion Inp.verts)ᶜ).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.mp hcompl
  simp only [mem_compl, mem_union, not_or] at hw hw'
  have hwD : ∀ a ∈ D, w ∉ a.verts := fun a ha h => hw.2 (mem_biUnion.mpr ⟨a, ha, h⟩)
  have hw'D : ∀ a ∈ D, w' ∉ a.verts := fun a ha h => hw'.2 (mem_biUnion.mpr ⟨a, ha, h⟩)
  have hneS : ∀ x ∈ S, ∀ y : Fin n, y ∉ S → x ≠ y := fun x hx y hy h => hy (h ▸ hx)
  -- every ordered pair `(i, v)` of `S` is separated by a read input that mentions `v`
  have hsep : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D, v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false := by
    intro i hi v hv hiv
    have hiw := hneS i hi w hw.1
    have hiw' := hneS i hi w' hw'.1
    have hvw := hneS v hv w hw.1
    have hg : F (fun a => a.val {i, w, w'}) = true := by
      rw [hc _ (card_eq_three.mpr ⟨i, w, w', hiw, hiw', hww, rfl⟩)]
      have hsub : ({i, w, w'} : Finset (Fin n)) ∩ S ⊆ {i} := by
        intro x hx
        simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
        rcases hx with ⟨rfl | rfl | rfl, hx⟩
        · rfl
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_5
        · exact absurd hx hw.1
        · exact absurd hx hw'.1
      simpa using card_le_card hsub
    have hb : F (fun a => a.val {i, v, w}) = false := by
      rw [← Bool.not_eq_true, hc _ (card_eq_three.mpr ⟨i, v, w, hiv, hiw, hvw, rfl⟩)]
      have hsub : ({i, v} : Finset (Fin n)) ⊆ {i, v, w} ∩ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        simp only [mem_inter, mem_insert, mem_singleton]
        rcases hx with rfl | rfl
        · exact ⟨Or.inl rfl, hi⟩
        · exact ⟨Or.inr (Or.inl rfl), hv⟩
      have h1 := card_le_card hsub
      rw [card_pair hiv] at h1
      omega
    obtain ⟨a, ha, hag, hab⟩ := exists_separating_input hmono hg hb
    exact ⟨a, ha, Inp.mem_verts_of_sep_triple hiv hiw hiw' hvw hww (hwD a ha) (hw'D a ha)
      hag hab, hag, hab⟩
  -- every `v ∈ S` is served by one input with no other element of `S`, or by two inputs
  have hcov : ∀ v ∈ S, (∃ a ∈ D, v ∈ a.verts ∧ (a.verts ∩ S).card = 1) ∨
      (∃ a₁ ∈ D, ∃ a₂ ∈ D, a₁ ≠ a₂ ∧ v ∈ a₁.verts ∧ v ∈ a₂.verts) := by
    intro v hv
    by_cases h2 : ∃ a₁ ∈ D, ∃ a₂ ∈ D, a₁ ≠ a₂ ∧ v ∈ a₁.verts ∧ v ∈ a₂.verts
    · exact Or.inr h2
    left
    have huniq : ∀ a₁ ∈ D, ∀ a₂ ∈ D, v ∈ a₁.verts → v ∈ a₂.verts → a₁ = a₂ := by
      intro a₁ h₁ a₂ h₂ hv₁ hv₂
      by_contra hne
      exact h2 ⟨a₁, h₁, a₂, h₂, hne, hv₁, hv₂⟩
    obtain ⟨i₀, hi₀, hi₀v⟩ := exists_mem_ne (show 1 < S.card by omega) v
    obtain ⟨a, ha, hva, -, -⟩ := hsep i₀ hi₀ v hv hi₀v
    refine ⟨a, ha, hva, ?_⟩
    have hEq : a.verts ∩ S = {v} := by
      ext x
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hxa, hxS⟩
        by_contra hxv
        have hne : ((S.erase v).erase x).Nonempty := by
          rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hxv, hxS⟩),
            card_erase_of_mem hv]
          omega
        obtain ⟨i', hi'⟩ := hne
        rw [mem_erase, mem_erase] at hi'
        obtain ⟨hi'x, hi'v, hi'S⟩ := hi'
        obtain ⟨b, hb, hvb, hgb, hbb⟩ := hsep x hxS v hv hxv
        obtain ⟨b', hb', hvb', -, hbb'⟩ := hsep i' hi'S v hv hi'v
        have e1 : b = a := huniq b hb a ha hvb hva
        have e2 : b' = a := huniq b' hb' a ha hvb' hva
        rw [e1] at hgb hbb
        rw [e2] at hbb'
        exact Inp.not_mem_verts_of_sep_triple_two (Ne.symm hi'x) hxv hi'v
          (hneS x hxS w hw.1) (hneS x hxS w' hw'.1) (hneS i' hi'S w hw.1)
          (hneS v hv w hw.1) (hneS v hv w' hw'.1) hww (hwD a ha) (hw'D a ha)
          hgb hbb hbb' hxa
      · rintro rfl
        exact ⟨hva, hv⟩
    rw [hEq, card_singleton]
  have hk' := card_le_of_cover S D Inp.verts Inp.card_verts_le hcov
  omega

/-- **A1: sp406 Theorem 2, La2 lower bound.** For `n ≥ 2k + 2`, a monotone circuit over the
inputs of model 2 that is correct on all pairs has at least `⌈k/2⌉ - 1` gates. -/
theorem pair_lower_bound {k : ℕ} (hn : 2 * k + 2 ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : Circ (Inp n)) (hc : PairCorrectFn S c.eval) : (k + 1) / 2 - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact pair_lower_bound_of_read_set (by omega) S hS c.eval hc c.size D hD hmono

/-- A1 with the weaker hypothesis `n ≥ 2k + 1` (what the proof uses). -/
theorem pair_lower_bound' {k : ℕ} (hn : 2 * k + 1 ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : Circ (Inp n)) (hc : PairCorrectFn S c.eval) : (k + 1) / 2 - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact pair_lower_bound_of_read_set hn S hS c.eval hc c.size D hD hmono

/-- **B1: sp406 Theorem 2, Lb2 lower bound.** For `k ≥ 3` and `n ≥ 10k`, a monotone circuit
over the inputs of model 2 that is correct on all triples has at least `k - 1` gates. -/
theorem triple_lower_bound {k : ℕ} (hk : 3 ≤ k) (hn : 10 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact triple_lower_bound_of_read_set hk (by omega) S hS c.eval hc c.size D hD hmono

/-- B1 with the weaker hypothesis `n ≥ 3k` (what the proof uses). -/
theorem triple_lower_bound' {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact triple_lower_bound_of_read_set hk hn S hS c.eval hc c.size D hD hmono

/-- A1, gate-list model. -/
theorem pair_lower_bound_dag {k : ℕ} (hn : 2 * k + 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : PairCorrectFn S c.eval) :
    (k + 1) / 2 - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact pair_lower_bound_of_read_set (by omega) S hS c.eval hc c.size D hD hmono

/-- B1, gate-list model. -/
theorem triple_lower_bound_dag {k : ℕ} (hk : 3 ≤ k) (hn : 10 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact triple_lower_bound_of_read_set hk (by omega) S hS c.eval hc c.size D hD hmono

/-! ### La2, upper bound (A2): the AND of `R` over a matching of `S` -/

/-- The input `R_ab` for `a ≠ b`, in either order (`P_a` if `a = b`). -/
def Rpair (a b : Fin n) : Inp n :=
  if h : a < b then .R a b h else if h' : b < a then .R b a h' else .P a

private theorem wm__gh_jkivilin_7a0f616c_5 : True := trivial

theorem Rpair_pair {a b : Fin n} (hab : a ≠ b) {p : Finset (Fin n)} (hp : p.card = 2) :
    (Rpair a b).val p = true ↔ (a ∉ p ∧ b ∉ p) := by
  have key : ∀ (j l : Fin n) (h : j < l), (Inp.R j l h).val p = true ↔ (j ∉ p ∧ l ∉ p) := by
    intro j l h
    rw [R_pair h hp, disjoint_right]
    simp
  unfold Rpair
  split_ifs with h h'
  · exact key a b h
  · rw [key b a h']
    exact and_comm
  · exact absurd ((lt_or_gt_of_ne hab).resolve_left h) h'

/-- Pair up consecutive vertices of the list; a last unpaired vertex `a` gives `P_a`. -/
def matchInputs : List (Fin n) → List (Inp n)
  | [] => []
  | [a] => [.P a]
  | a :: b :: rest => Rpair a b :: matchInputs rest

theorem matchInputs_length : ∀ L : List (Fin n), (matchInputs L).length = (L.length + 1) / 2
  | [] => by simp [matchInputs]
  | [_] => by simp [matchInputs]
  | a :: b :: rest => by
    simp only [matchInputs, List.length_cons, matchInputs_length rest]
    omega

theorem matchInputs_val {p : Finset (Fin n)} (hp : p.card = 2) :
    ∀ L : List (Fin n), L.Nodup →
      ((∀ a ∈ matchInputs L, a.val p = true) ↔ ∀ x ∈ L, x ∉ p)
  | [], _ => by simp [matchInputs]
  | [a], _ => by simp [matchInputs, P_pair a hp]
  | a :: b :: rest, hL => by
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hL).1 (by simp [h])
    have hrest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hL).2).2
    simp only [matchInputs, List.forall_mem_cons, Rpair_pair hab hp,
      matchInputs_val hp rest hrest]
    tauto

/-- The AND of `R` over a matching of `S` (with one `P` if `|S|` is odd). -/
noncomputable def pairCircuit (S : Finset (Fin n)) : Circ (Inp n) :=
  Circ.andAll .T (matchInputs S.toList)

theorem pairCircuit_size (S : Finset (Fin n)) : (pairCircuit S).size = (S.card + 1) / 2 - 1 := by
  rw [pairCircuit, Circ.andAll_size, matchInputs_length, length_toList]

theorem matchInputs_ne_nil {S : Finset (Fin n)} (hk : 1 ≤ S.card) :
    matchInputs S.toList ≠ [] := by
  intro h
  have h1 := congrArg List.length h
  rw [matchInputs_length, length_toList, List.length_nil] at h1
  omega

theorem forall_toList_iff_disjoint (S p : Finset (Fin n)) :
    (∀ x ∈ S.toList, x ∉ p) ↔ Disjoint p S := by
  rw [disjoint_right]
  constructor
  · intro h x hx
    exact h x (mem_toList.mpr hx)
  · intro h x hx
    exact h (mem_toList.mp hx)

/-- La2, upper bound: the matching circuit is correct on pairs. -/
theorem pairCircuit_correct {S : Finset (Fin n)} (hk : 1 ≤ S.card) :
    PairCorrectFn S (pairCircuit S).eval := by
  intro p hp
  rw [pairCircuit, Circ.andAll_eval _ (matchInputs_ne_nil hk)]
  exact (matchInputs_val hp _ (nodup_toList S)).trans (forall_toList_iff_disjoint S p)

/-- **A2: sp406 Theorem 2, La2 upper bound.** For `k ≥ 1` some monotone circuit over the
inputs of model 2 is correct on all pairs and has `⌈k/2⌉ - 1` gates. -/
theorem pair_upper_bound {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = (k + 1) / 2 - 1 :=
  ⟨pairCircuit S, pairCircuit_correct (by omega), by rw [pairCircuit_size, hS]⟩

/-- **sp406 Theorem 2, La2 exactly.** For `k ≥ 1` and `n ≥ 2k + 2` the least number of gates
of a monotone circuit over the inputs of model 2 that is correct on all pairs is
`⌈k/2⌉ - 1`. -/
theorem pair_size_exact {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = s}
      ((k + 1) / 2 - 1) := by
  constructor
  · exact ⟨pairCircuit S, pairCircuit_correct (by omega), by rw [pairCircuit_size, hS]⟩
  · rintro s ⟨c, hc, rfl⟩
    exact pair_lower_bound hn S hS c hc

/-- The matching circuit as a gate list. -/
noncomputable def pairDag (S : Finset (Fin n)) : Dag (Inp n) :=
  Dag.andChain (m := (matchInputs S.toList).length - 1)
    (fun i => (matchInputs S.toList).getD i.val .T)

theorem pairDag_size (S : Finset (Fin n)) : (pairDag S).size = (S.card + 1) / 2 - 1 := by
  simp [pairDag, Dag.andChain, matchInputs_length, length_toList]

theorem pairDag_correct {S : Finset (Fin n)} (hk : 1 ≤ S.card) :
    PairCorrectFn S (pairDag S).eval := by
  intro p hp
  have hlen : (matchInputs S.toList).length = (matchInputs S.toList).length - 1 + 1 := by
    rw [matchInputs_length, length_toList]
    omega
  rw [pairDag, Dag.andChain_eval, Dag.forall_getD hlen Inp.T (fun a => a.val p = true)]
  exact (matchInputs_val hp _ (nodup_toList S)).trans (forall_toList_iff_disjoint S p)

/-- A2, gate-list model. -/
theorem pair_upper_bound_dag {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Dag (Inp n), PairCorrectFn S c.eval ∧ c.size = (k + 1) / 2 - 1 :=
  ⟨pairDag S, pairDag_correct (by omega), by rw [pairDag_size, hS]⟩

/-- La2 exactly, gate-list model. -/
theorem pair_size_exact_dag {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    IsLeast {s : ℕ | ∃ c : Dag (Inp n), PairCorrectFn S c.eval ∧ c.size = s}
      ((k + 1) / 2 - 1) := by
  constructor
  · exact ⟨pairDag S, pairDag_correct (by omega), by rw [pairDag_size, hS]⟩
  · rintro s ⟨c, hc, rfl⟩
    exact pair_lower_bound_dag hn S hS c hc

/-! ### Lb2, upper bound (B2)

On triples `Q_v = [v ∉ t]`. Going through the vertices `v₁, v₂, …` of `S`, keep two wires:
`f` = "at most one of the vertices so far is in `t`" and `z` = "none is". The next vertex `v`
gives `f' = (f ∧ Q_v) ∨ z` and `z' = z ∧ Q_v` (three gates; the last vertex needs only `f'`,
two gates). The start is `f = Q_{v₁} ∨ Q_{v₂}`, `z = Q_{v₁} ∧ Q_{v₂}`. For `k ≥ 3` this is
`2 + 3 (k - 3) + 2 = 3k - 5` gates. (sp406 uses prefix and suffix ANDs with `4k - 7` gates.) -/

/-- None of the vertices of `L` is in `t`. -/
def NoneIn (L : List (Fin n)) (t : Finset (Fin n)) : Prop := ∀ v ∈ L, v ∉ t

/-- At most one of the vertices of `L` is in `t`. -/
def AtMostOneIn (L : List (Fin n)) (t : Finset (Fin n)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, u ∈ t → v ∈ t → u = v

theorem noneIn_cons {v : Fin n} {L : List (Fin n)} {t : Finset (Fin n)} :
    NoneIn (v :: L) t ↔ v ∉ t ∧ NoneIn L t := List.forall_mem_cons

theorem atMostOneIn_of_noneIn {L : List (Fin n)} {t : Finset (Fin n)} (h : NoneIn L t) :
    AtMostOneIn L t :=
  fun u hu _ _ hut _ => absurd hut (h u hu)

theorem atMostOneIn_cons {v : Fin n} {L : List (Fin n)} {t : Finset (Fin n)} (hv : v ∉ L) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_6
    AtMostOneIn (v :: L) t ↔ (v ∉ t ∧ AtMostOneIn L t) ∨ (v ∈ t ∧ NoneIn L t) := by
  constructor
  · intro h
    by_cases hvt : v ∈ t
    · right
      refine ⟨hvt, fun u hu hut => ?_⟩
      have := h u (List.mem_cons_of_mem v hu) v (by simp) hut hvt
      exact hv (this ▸ hu)
    · left
      exact ⟨hvt, fun u hu x hx hut hxt =>
        h u (List.mem_cons_of_mem v hu) x (List.mem_cons_of_mem v hx) hut hxt⟩
  · rintro (⟨hvt, h⟩ | ⟨hvt, h⟩) u hu x hx hut hxt
    · rw [List.mem_cons] at hu hx
      rcases hu with rfl | hu
      · exact absurd hut hvt
      rcases hx with rfl | hx
      · exact absurd hxt hvt
      exact h u hu x hx hut hxt
    · rw [List.mem_cons] at hu hx
      rcases hu with rfl | hu
      · rcases hx with rfl | hx
        · rfl
        · exact absurd hxt (h x hx)
      · exact absurd hut (h u hu)

private theorem wm__gh_jkivilin_7a0f616c_6 : True := trivial

theorem atMostOneIn_toList (S t : Finset (Fin n)) :
    AtMostOneIn S.toList t ↔ (t ∩ S).card ≤ 1 := by
  rw [card_le_one]
  simp only [AtMostOneIn, mem_toList, mem_inter]
  constructor
  · rintro h a ⟨hat, haS⟩ b ⟨hbt, hbS⟩
    exact h a haS b hbS hat hbt
  · intro h u hu v hv hut hvt
    exact h u ⟨hut, hu⟩ v ⟨hvt, hv⟩

theorem gateVal_true (u v : Bool) : Circ.gateVal true u v = (u && v) := rfl

theorem gateVal_false (u v : Bool) : Circ.gateVal false u v = (u || v) := rfl

/-- The chain: with wires `f`, `z` (and `q x` the wire of `Q_x`), process the vertex `v` and
then the list `L`; output the final `f`. -/
def tripleChain : {κ : Type} → (Fin n → κ) → κ → κ → Fin n → List (Fin n) → Circ κ
  | _, q, f, z, v, [] => .gate true f (q v) (.gate false none (some z) (.out none))
  | _, q, f, z, v, v' :: rest =>
    .gate true f (q v) (.gate false none (some z)
      (.gate true (some (some z)) (some (some (q v)))
        (tripleChain (fun x => some (some (some (q x)))) (some none) none v' rest)))

theorem tripleChain_size : ∀ (L : List (Fin n)) {κ : Type} (q : Fin n → κ) (f z : κ)
    (v : Fin n), (tripleChain q f z v L).size = 3 * L.length + 2
  | [], _, _, _, _, _ => by simp [tripleChain, Circ.size]
  | v' :: rest, _, q, f, z, v => by
    simp only [tripleChain, Circ.size, tripleChain_size rest, List.length_cons]
    omega

theorem tripleChain_eval (t : Finset (Fin n)) : ∀ (L : List (Fin n)) (v : Fin n),
    (v :: L).Nodup → ∀ {κ : Type} (q : Fin n → κ) (f z : κ) (inp : κ → Bool),
    (∀ x, inp (q x) = true ↔ x ∉ t) → (inp z = true → inp f = true) →
    ((tripleChain q f z v L).eval inp = true ↔
      (inp f = true ∧ NoneIn (v :: L) t) ∨ (inp z = true ∧ AtMostOneIn (v :: L) t))
  | [], v, _, _, q, f, z, inp, hq, _ => by
    have h1 : NoneIn [v] t ↔ v ∉ t := by simp [NoneIn]
    have h2 : AtMostOneIn [v] t := by
      intro u hu x hx _ _
      simp only [List.mem_singleton] at hu hx
      rw [hu, hx]
    simp only [tripleChain, Circ.eval, Circ.extend, gateVal_true, gateVal_false]
    rw [h1, ← hq v]
    simp [h2]
  | v' :: rest, v, hL, _, q, f, z, inp, hq, hzf => by
    have hv : v ∉ v' :: rest := (List.nodup_cons.mp hL).1
    have hL' : (v' :: rest).Nodup := (List.nodup_cons.mp hL).2
    have hNA := @atMostOneIn_of_noneIn _ (v' :: rest) t
    simp only [tripleChain, Circ.eval, Circ.extend]
    rw [tripleChain_eval t rest v' hL']
    · rw [noneIn_cons (L := v' :: rest), atMostOneIn_cons hv]
      simp only [Circ.extend, gateVal_true, gateVal_false, Bool.and_eq_true, Bool.or_eq_true]
      rw [hq v]
      tauto
    · intro x
      exact hq x
    · simp only [Circ.extend, gateVal_true, gateVal_false, Bool.and_eq_true, Bool.or_eq_true]
      tauto

/-- The Lb2 circuit for the vertex list `L` (meant for `L.length ≥ 3`). -/
def tripleCircuitOfList : List (Fin n) → Circ (Inp n)
  | v₁ :: v₂ :: v₃ :: rest =>
    .gate false (.Q v₁) (.Q v₂) (.gate true (some (.Q v₁)) (some (.Q v₂))
      (tripleChain (fun x => some (some (.Q x))) (some none) none v₃ rest))
  | _ => .out .T

theorem tripleCircuitOfList_size : ∀ L : List (Fin n), 3 ≤ L.length →
    (tripleCircuitOfList L).size = 3 * L.length - 5
  | _ :: _ :: _ :: rest, _ => by
    simp only [tripleCircuitOfList, Circ.size, tripleChain_size, List.length_cons]
    omega
  | [], h | [_], h | [_, _], h => by simp at h

theorem tripleCircuitOfList_eval {t : Finset (Fin n)} (ht : t.card = 3) :
    ∀ L : List (Fin n), 3 ≤ L.length → L.Nodup →
      ((tripleCircuitOfList L).eval (fun a => a.val t) = true ↔ AtMostOneIn L t)
  | v₁ :: v₂ :: v₃ :: rest, _, hL => by
    have hv₁ : v₁ ∉ v₂ :: v₃ :: rest := (List.nodup_cons.mp hL).1
    have hL₂ : (v₂ :: v₃ :: rest).Nodup := (List.nodup_cons.mp hL).2
    have hv₂ : v₂ ∉ v₃ :: rest := (List.nodup_cons.mp hL₂).1
    have hL₃ : (v₃ :: rest).Nodup := (List.nodup_cons.mp hL₂).2
    have hNA := @atMostOneIn_of_noneIn _ (v₃ :: rest) t
    simp only [tripleCircuitOfList, Circ.eval, Circ.extend]
    rw [tripleChain_eval t rest v₃ hL₃]
    · rw [atMostOneIn_cons hv₁, atMostOneIn_cons hv₂, noneIn_cons (L := v₃ :: rest)]
      simp only [Circ.extend, gateVal_true, gateVal_false, Bool.and_eq_true, Bool.or_eq_true]
      rw [Q_triple v₁ ht, Q_triple v₂ ht]
      tauto
    · intro x
      exact Q_triple x ht
    · simp only [Circ.extend, gateVal_true, gateVal_false, Bool.and_eq_true, Bool.or_eq_true]
      tauto
  | [], h, _ | [_], h, _ | [_, _], h, _ => by simp at h

/-- The Lb2 circuit for `S`. -/
noncomputable def tripleCircuit (S : Finset (Fin n)) : Circ (Inp n) :=
  tripleCircuitOfList S.toList

theorem tripleCircuit_size {S : Finset (Fin n)} (hk : 3 ≤ S.card) :
    (tripleCircuit S).size = 3 * S.card - 5 := by
  rw [tripleCircuit, tripleCircuitOfList_size _ (by rw [length_toList]; exact hk),
    length_toList]

/-- Lb2, upper bound: the chain circuit is correct on triples. -/
theorem tripleCircuit_correct {S : Finset (Fin n)} (hk : 3 ≤ S.card) :
    TripleCorrectFn S (tripleCircuit S).eval := by
  intro p hp
  rw [tripleCircuit, tripleCircuitOfList_eval hp _ (by rw [length_toList]; exact hk)
    (nodup_toList S), atMostOneIn_toList]

/-- **B2: sp406 Theorem 2, Lb2 upper bound.** For `k ≥ 3` some monotone circuit over the
inputs of model 2 is correct on all triples and has at most `4k - 7` gates. -/
theorem triple_upper_bound {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size ≤ 4 * k - 7 :=
  ⟨tripleCircuit S, tripleCircuit_correct (by omega), by
    rw [tripleCircuit_size (by omega), hS]
    omega⟩

/-- The circuit of `triple_upper_bound` has `3k - 5` gates. -/
theorem triple_upper_bound_three_mul {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = 3 * k - 5 :=
  ⟨tripleCircuit S, tripleCircuit_correct (by omega), by rw [tripleCircuit_size (by omega), hS]⟩

/-! ### From straight-line programs to gate lists

`Circ.toDag` compiles a `Circ` into a `Dag` with the same number of gates and the same
function; it transfers the upper bounds to the gate-list model (used for B2 and C). -/

namespace Dag

variable {ι : Type}

/-- Two gate lists that agree on their first `m` gates have the same gate values there. -/
theorem gateValue_congr {c c' : Dag ι} {m : ℕ} (hm : m ≤ c.size) (hm' : m ≤ c'.size)
    (hand : ∀ (g : ℕ) (h : g < m), c.isAnd ⟨g, by omega⟩ = c'.isAnd ⟨g, by omega⟩)
    (hl : ∀ (g : ℕ) (h : g < m), lift (c.left ⟨g, by omega⟩) = lift (c'.left ⟨g, by omega⟩))
    (hr : ∀ (g : ℕ) (h : g < m),
      lift (c.right ⟨g, by omega⟩) = lift (c'.right ⟨g, by omega⟩))
    (inp : ι → Bool) : ∀ g : ℕ, g < m → c.gateValue inp g = c'.gateValue inp g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    have hw : ∀ w : ι ⊕ ℕ, (∀ j : ℕ, Sum.inr j = w → j < g) →
        c.wireValue inp w = c'.wireValue inp w := by
      intro w hw
      cases w with
      | inl a => rfl
      | inr j =>
        have hj := hw j rfl
        exact ih j hj (by omega)
    rw [gateValue_eq c inp (by omega : g < c.size), gateValue_eq c' inp (by omega : g < c'.size),
      hand g hg, hl g hg, hr g hg]
    congr 1
    · exact hw _ (fun j hj => lt_of_inr_eq_lift hj)
    · exact hw _ (fun j hj => lt_of_inr_eq_lift hj)

theorem lift_map_castLE {m m' : ℕ} (h : m ≤ m') (w : ι ⊕ Fin m) :
    lift (Sum.map id (Fin.castLE h) w) = lift w := by
  cases w <;> rfl

/-- Append one gate (AND if `b`) on the wires `l`, `r`. -/
def snoc (d : Dag ι) (b : Bool) (l r : ι ⊕ Fin d.size) : Dag ι where
  size := d.size + 1
  isAnd g := if h : g.val < d.size then d.isAnd ⟨g.val, h⟩ else b
  left g := if h : g.val < d.size then d.left ⟨g.val, h⟩
    else Sum.map id (Fin.castLE (by omega)) l
  right g := if h : g.val < d.size then d.right ⟨g.val, h⟩
    else Sum.map id (Fin.castLE (by omega)) r
  out := Sum.map id Fin.castSucc d.out

theorem snoc_gateValue_lt (d : Dag ι) (b : Bool) (l r : ι ⊕ Fin d.size) (inp : ι → Bool)
    {g : ℕ} (hg : g < d.size) : (d.snoc b l r).gateValue inp g = d.gateValue inp g :=
  gateValue_congr (c := d.snoc b l r) (c' := d) (m := d.size) (Nat.le_succ _) le_rfl
    (fun g h => by simp [snoc, h]) (fun g h => by simp [snoc, h])
    (fun g h => by simp [snoc, h]) inp g hg

theorem snoc_wireValue (d : Dag ι) (b : Bool) (l r : ι ⊕ Fin d.size) (inp : ι → Bool)
    (w : ι ⊕ Fin d.size) : (d.snoc b l r).wireValue inp (lift w) = d.wireValue inp (lift w) := by
  cases w with
  | inl a => rfl
  | inr j => exact snoc_gateValue_lt d b l r inp j.isLt

theorem snoc_gateValue_last (d : Dag ι) (b : Bool) (l r : ι ⊕ Fin d.size) (inp : ι → Bool) :
    (d.snoc b l r).gateValue inp d.size =
      Circ.gateVal b (d.wireValue inp (lift l)) (d.wireValue inp (lift r)) := by
  have hlt : d.size < (d.snoc b l r).size := Nat.lt_succ_self d.size
  rw [gateValue_eq (d.snoc b l r) inp hlt]
  have h1 : (d.snoc b l r).isAnd ⟨d.size, hlt⟩ = b := by simp [snoc]
  have h2 : lift ((d.snoc b l r).left ⟨d.size, hlt⟩) = lift l := by
    simp only [snoc, lt_irrefl, ↓reduceDIte]
    exact lift_map_castLE _ l
  have h3 : lift ((d.snoc b l r).right ⟨d.size, hlt⟩) = lift r := by
    simp only [snoc, lt_irrefl, ↓reduceDIte]
    exact lift_map_castLE _ r
  rw [h1, h2, h3, snoc_wireValue, snoc_wireValue]

/-- The wire map after appending a gate: `none` is the new gate. -/
def snocEnv (d : Dag ι) (b : Bool) (l r : ι ⊕ Fin d.size) {κ : Type}
    (env : κ → ι ⊕ Fin d.size) : Option κ → ι ⊕ Fin (d.snoc b l r).size
  | none => .inr ⟨d.size, Nat.lt_succ_self _⟩
  | some a => Sum.map id (Fin.castLE (Nat.le_succ _)) (env a)

/-- The same gates with another output wire. -/
def setOut (d : Dag ι) (o : ι ⊕ Fin d.size) : Dag ι := { d with out := o }

theorem setOut_eval (d : Dag ι) (o : ι ⊕ Fin d.size) (inp : ι → Bool) :
    (d.setOut o).eval inp = d.wireValue inp (lift o) := by
  cases o with
  | inl a => rfl
  | inr j =>
    exact gateValue_congr (c := d.setOut (.inr j)) (c' := d) (m := d.size) le_rfl le_rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) inp j.val j.isLt

/-- The gate list with no gates and output `a`. -/
def empty (a : ι) : Dag ι where
  size := 0
  isAnd g := g.elim0
  left g := g.elim0
  right g := g.elim0
  out := .inl a

end Dag

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_7
/-- Compile a straight-line program on top of the gate list `d`; `env` gives the wire of `d`
for each wire of the program. -/
def Circ.compile {ι : Type} : {κ : Type} → Circ κ → (d : Dag ι) → (κ → ι ⊕ Fin d.size) →
    Dag ι
  | _, .out a, d, env => d.setOut (env a)
  | _, .gate b l r rest, d, env =>
    rest.compile (d.snoc b (env l) (env r)) (d.snocEnv b (env l) (env r) env)

private theorem wm__gh_jkivilin_7a0f616c_7 : True := trivial

theorem Circ.compile_size {ι : Type} : ∀ {κ : Type} (c : Circ κ) (d : Dag ι)
    (env : κ → ι ⊕ Fin d.size), (c.compile d env).size = d.size + c.size
  | _, .out _, _, _ => rfl
  | _, .gate b l r rest, d, env => by
    rw [Circ.compile, Circ.compile_size rest]
    simp only [Dag.snoc, Circ.size]
    omega

theorem Circ.compile_eval {ι : Type} : ∀ {κ : Type} (c : Circ κ) (d : Dag ι)
    (env : κ → ι ⊕ Fin d.size) (inp : ι → Bool),
    (c.compile d env).eval inp = c.eval (fun x => d.wireValue inp (Dag.lift (env x)))
  | _, .out a, d, env, inp => by
    rw [Circ.compile, Dag.setOut_eval]
    rfl
  | _, .gate b l r rest, d, env, inp => by
    rw [Circ.compile, Circ.compile_eval rest, Circ.eval]
    congr 1
    funext o
    cases o with
    | none =>
      show (d.snoc b (env l) (env r)).gateValue inp d.size = _
      rw [Dag.snoc_gateValue_last]
      rfl
    | some a =>
      show (d.snoc b (env l) (env r)).wireValue inp
          (Dag.lift (Sum.map id (Fin.castLE (Nat.le_succ _)) (env a))) =
        d.wireValue inp (Dag.lift (env a))
      rw [Dag.lift_map_castLE, Dag.snoc_wireValue]

/-- Some wire of the program (the output of the empty gate list it is compiled onto). -/
def Circ.someWire {ι : Type} : Circ ι → ι
  | .out a => a
  | .gate _ l _ _ => l

/-- The straight-line program as a gate list. -/
def Circ.toDag {ι : Type} (c : Circ ι) : Dag ι :=
  c.compile (Dag.empty c.someWire) (fun a => .inl a)

theorem Circ.toDag_size {ι : Type} (c : Circ ι) : c.toDag.size = c.size := by
  rw [Circ.toDag, Circ.compile_size]
  simp [Dag.empty]

theorem Circ.toDag_eval {ι : Type} (c : Circ ι) : c.toDag.eval = c.eval := by
  funext inp
  rw [Circ.toDag, Circ.compile_eval]
  rfl

/-- **B2, gate-list model.** -/
theorem triple_upper_bound_dag {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size ≤ 4 * k - 7 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound hk S hS
  exact ⟨c.toDag, by rw [Circ.toDag_eval]; exact hc, by rw [Circ.toDag_size]; exact hs⟩

/-- **sp406 Theorem 2, Lb2 range.** For `k ≥ 3` and `n ≥ 10k` the least number of gates of a
monotone circuit over the inputs of model 2 that is correct on all triples lies in
`[k - 1, 4k - 7]`. -/
theorem triple_size_bounds {k : ℕ} (hk : 3 ≤ k) (hn : 10 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 4 * k - 7 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound hk S hS
  exact ⟨triple_lower_bound hk hn S hS c hc, (hb.2 ⟨c', hc', rfl⟩).trans hs'⟩

/-- Lb2 range, gate-list model. -/
theorem triple_size_bounds_dag {k : ℕ} (hk : 3 ≤ k) (hn : 10 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 4 * k - 7 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_dag hk S hS
  exact ⟨triple_lower_bound_dag hk hn S hS c hc, (hb.2 ⟨c', hc', rfl⟩).trans hs'⟩

/-! ### Lb2, a smaller upper bound: the pair-step chain

On triples `R_uv = [at most one of u, v is in t]` and `V_uv = [neither is in t]` are free
inputs (`R_triple`, `V_triple`). Start `f = R_{v₁v₂}`, `z = V_{v₁v₂}` (no gates); each next
pair `(u, v)` gives `f' = (f ∧ V_uv) ∨ (z ∧ R_uv)` and `z' = z ∧ V_uv` (4 gates; 3 for the
last pair, which needs no `z'`); a last single vertex `v` gives `f' = (f ∧ Q_v) ∨ z` (2 gates).
For `k ≥ 3` this is `2k - 5` gates for even `k` and `2k - 4` for odd `k`. (Planner's review of
sp422, item 4.) -/

/-- The input `V_ab` for `a ≠ b`, in either order (`Q_a` if `a = b`). -/
def Vpair (a b : Fin n) : Inp n :=
  if h : a < b then .V a b h else if h' : b < a then .V b a h' else .Q a

theorem Rpair_triple {a b : Fin n} (hab : a ≠ b) {t : Finset (Fin n)} (ht : t.card = 3) :
    (Rpair a b).val t = true ↔ ¬(a ∈ t ∧ b ∈ t) := by
  have key : ∀ (j l : Fin n) (h : j < l), (Inp.R j l h).val t = true ↔ ¬(j ∈ t ∧ l ∈ t) := by
    intro j l h
    rw [R_triple h ht, insert_subset_iff, singleton_subset_iff]
  unfold Rpair
  split_ifs with h h'
  · exact key a b h
  · rw [key b a h']
    exact not_congr and_comm
  · exact absurd ((lt_or_gt_of_ne hab).resolve_left h) h'

theorem Vpair_triple {a b : Fin n} (hab : a ≠ b) {t : Finset (Fin n)} (ht : t.card = 3) :
    (Vpair a b).val t = true ↔ (a ∉ t ∧ b ∉ t) := by
  have key : ∀ (j l : Fin n) (h : j < l), (Inp.V j l h).val t = true ↔ (j ∉ t ∧ l ∉ t) := by
    intro j l h
    rw [V_triple h ht, disjoint_right]
    simp
  unfold Vpair
  split_ifs with h h'
  · exact key a b h
  · rw [key b a h']
    exact and_comm
  · exact absurd ((lt_or_gt_of_ne hab).resolve_left h) h'

theorem noneIn_nil (t : Finset (Fin n)) : NoneIn ([] : List (Fin n)) t :=
  fun _ hv => absurd hv List.not_mem_nil

theorem atMostOneIn_singleton (v : Fin n) (t : Finset (Fin n)) : AtMostOneIn [v] t := by
  intro u hu x hx _ _
  simp only [List.mem_singleton] at hu hx
  rw [hu, hx]

/-- The pair-step chain: with wires `f`, `z` (and `r x y`, `w x y`, `q x` the wires of `R_xy`,
`V_xy`, `Q_x`), process the list two vertices at a time; output the final `f`. -/
def pairChain : {κ : Type} → (Fin n → Fin n → κ) → (Fin n → Fin n → κ) → (Fin n → κ) →
    κ → κ → List (Fin n) → Circ κ
  | _, _, _, _, f, _, [] => .out f
  | _, _, _, q, f, z, [v] => .gate true f (q v) (.gate false none (some z) (.out none))
  | _, r, w, _, f, z, [u, v] =>
    .gate true f (w u v) (.gate true (some z) (some (r u v))
      (.gate false (some none) none (.out none)))
  | _, r, w, q, f, z, u :: v :: x :: rest =>
    .gate true f (w u v) (.gate true (some z) (some (r u v))
      (.gate false (some none) none
        (.gate true (some (some (some z))) (some (some (some (w u v))))
          (pairChain (fun a b => some (some (some (some (r a b)))))
            (fun a b => some (some (some (some (w a b)))))
            (fun a => some (some (some (some (q a))))) (some none) none (x :: rest)))))

theorem pairChain_size : ∀ (L : List (Fin n)) {κ : Type} (r w : Fin n → Fin n → κ)
    (q : Fin n → κ) (f z : κ),
    (pairChain r w q f z L).size = 2 * L.length + L.length % 2 - 1
  | [], _, _, _, _, _, _ => by simp [pairChain, Circ.size]
  | [_], _, _, _, _, _, _ => by simp [pairChain, Circ.size]
  | [_, _], _, _, _, _, _, _ => by simp [pairChain, Circ.size]
  | _ :: _ :: x :: rest, _, r, w, q, f, z => by
    simp only [pairChain, Circ.size, pairChain_size (x :: rest), List.length_cons]
    omega

theorem pairChain_eval (t : Finset (Fin n)) : ∀ (L : List (Fin n)), L.Nodup →
    ∀ {κ : Type} (r w : Fin n → Fin n → κ) (q : Fin n → κ) (f z : κ) (inp : κ → Bool),
    (∀ x y, x ≠ y → (inp (r x y) = true ↔ ¬(x ∈ t ∧ y ∈ t))) →
    (∀ x y, x ≠ y → (inp (w x y) = true ↔ (x ∉ t ∧ y ∉ t))) →
    (∀ x, inp (q x) = true ↔ x ∉ t) → (inp z = true → inp f = true) →
    ((pairChain r w q f z L).eval inp = true ↔
      (inp f = true ∧ NoneIn L t) ∨ (inp z = true ∧ AtMostOneIn L t))
  | [], _, _, _, _, _, f, z, inp, _, _, _, hzf => by
    have h1 := noneIn_nil t
    simp only [pairChain, Circ.eval]
    constructor
    · intro h
      exact Or.inl ⟨h, h1⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact hzf h
  | [v], _, _, _, _, q, f, z, inp, _, _, hq, _ => by
    have h1 : NoneIn [v] t ↔ v ∉ t := by simp [NoneIn]
    simp only [pairChain, Circ.eval, Circ.extend, gateVal_true, gateVal_false]
    rw [h1, ← hq v]
    simp [atMostOneIn_singleton]
  | [u, v], hL, _, r, w, _, f, z, inp, hr, hw, _, _ => by
    have hu : u ∉ [v] := (List.nodup_cons.mp hL).1
    have huv : u ≠ v := fun h => hu (by simp [h])
    simp only [pairChain, Circ.eval, Circ.extend, gateVal_true, gateVal_false,
      Bool.and_eq_true, Bool.or_eq_true]
    rw [hr u v huv, hw u v huv, atMostOneIn_cons hu]
    simp only [noneIn_cons, noneIn_nil, atMostOneIn_singleton, and_true]
    tauto
  | u :: v :: x :: rest, hL, _, r, w, q, f, z, inp, hr, hw, hq, hzf => by
    have hu : u ∉ v :: x :: rest := (List.nodup_cons.mp hL).1
    have hL₂ : (v :: x :: rest).Nodup := (List.nodup_cons.mp hL).2
    have hv : v ∉ x :: rest := (List.nodup_cons.mp hL₂).1
    have hL₃ : (x :: rest).Nodup := (List.nodup_cons.mp hL₂).2
    have huv : u ≠ v := fun h => hu (by simp [h])
    have hNA := @atMostOneIn_of_noneIn _ (x :: rest) t
    simp only [pairChain, Circ.eval, Circ.extend]
    rw [pairChain_eval t (x :: rest) hL₃]
    · rw [atMostOneIn_cons hu, atMostOneIn_cons hv, noneIn_cons (L := v :: x :: rest),
        noneIn_cons (L := x :: rest)]
      simp only [Circ.extend, gateVal_true, gateVal_false, Bool.and_eq_true, Bool.or_eq_true]
      rw [hr u v huv, hw u v huv]
      tauto
    · intro a b hab
      exact hr a b hab
    · intro a b hab
      exact hw a b hab
    · intro a
      exact hq a
    · simp only [Circ.extend, gateVal_true, gateVal_false, Bool.and_eq_true, Bool.or_eq_true]
      tauto

/-- The pair-step circuit for the vertex list `L` (meant for `L.length ≥ 2`). -/
def pairStepCircuitOfList : List (Fin n) → Circ (Inp n)
  | v₁ :: v₂ :: rest => pairChain Rpair Vpair Inp.Q (Rpair v₁ v₂) (Vpair v₁ v₂) rest
  | _ => .out .T

theorem pairStepCircuitOfList_size : ∀ L : List (Fin n), 2 ≤ L.length →
    (pairStepCircuitOfList L).size = 2 * L.length + L.length % 2 - 5
  | _ :: _ :: rest, _ => by
    simp only [pairStepCircuitOfList, pairChain_size, List.length_cons]
    omega
  | [], h | [_], h => by simp at h

theorem pairStepCircuitOfList_eval {t : Finset (Fin n)} (ht : t.card = 3) :
    ∀ L : List (Fin n), 2 ≤ L.length → L.Nodup →
      ((pairStepCircuitOfList L).eval (fun a => a.val t) = true ↔ AtMostOneIn L t)
  | v₁ :: v₂ :: rest, _, hL => by
    have hv₁ : v₁ ∉ v₂ :: rest := (List.nodup_cons.mp hL).1
    have hL₂ : (v₂ :: rest).Nodup := (List.nodup_cons.mp hL).2
    have hv₂ : v₂ ∉ rest := (List.nodup_cons.mp hL₂).1
    have hL₃ : rest.Nodup := (List.nodup_cons.mp hL₂).2
    have h12 : v₁ ≠ v₂ := fun h => hv₁ (by simp [h])
    have hNA := @atMostOneIn_of_noneIn _ rest t
    simp only [pairStepCircuitOfList]
    rw [pairChain_eval t rest hL₃]
    · rw [Rpair_triple h12 ht, Vpair_triple h12 ht, atMostOneIn_cons hv₁, atMostOneIn_cons hv₂,
        noneIn_cons (L := rest)]
      tauto
    · intro a b hab
      exact Rpair_triple hab ht
    · intro a b hab
      exact Vpair_triple hab ht
    · intro a
      exact Q_triple a ht
    · rw [Rpair_triple h12 ht, Vpair_triple h12 ht]
      tauto
  | [], h, _ | [_], h, _ => by simp at h

/-- The pair-step circuit for `S`. -/
noncomputable def pairStepCircuit (S : Finset (Fin n)) : Circ (Inp n) :=
  pairStepCircuitOfList S.toList

theorem pairStepCircuit_size {S : Finset (Fin n)} (hk : 2 ≤ S.card) :
    (pairStepCircuit S).size = 2 * S.card + S.card % 2 - 5 := by
  rw [pairStepCircuit, pairStepCircuitOfList_size _ (by rw [length_toList]; exact hk),
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_8
    length_toList]

private theorem wm__gh_jkivilin_7a0f616c_8 : True := trivial

theorem pairStepCircuit_correct {S : Finset (Fin n)} (hk : 2 ≤ S.card) :
    TripleCorrectFn S (pairStepCircuit S).eval := by
  intro p hp
  rw [pairStepCircuit, pairStepCircuitOfList_eval hp _ (by rw [length_toList]; exact hk)
    (nodup_toList S), atMostOneIn_toList]

/-- **Lb2 upper bound, pair-step chain, exact size.** For `k ≥ 2` some monotone circuit over the
inputs of model 2 is correct on all triples and has `2k - 5` gates for even `k`, `2k - 4` for
odd `k` (`0` for `k = 2`). -/
theorem triple_upper_bound_pairstep_exact {k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = 2 * k - 5 + k % 2 :=
  ⟨pairStepCircuit S, pairStepCircuit_correct (by omega), by
    rw [pairStepCircuit_size (by omega), hS]
    omega⟩

/-- **Lb2 upper bound, pair-step chain.** For `k ≥ 3` some monotone circuit over the inputs of
model 2 is correct on all triples and has at most `2k - 4` gates. -/
theorem triple_upper_bound_pairstep {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size ≤ 2 * k - 4 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact (by omega) S hS
  exact ⟨c, hc, by omega⟩

/-- The pair-step bounds, gate-list model (exact size). -/
theorem triple_upper_bound_pairstep_exact_dag {k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = 2 * k - 5 + k % 2 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact hk S hS
  exact ⟨c.toDag, by rw [Circ.toDag_eval]; exact hc, by rw [Circ.toDag_size]; exact hs⟩

/-- The pair-step bound, gate-list model. -/
theorem triple_upper_bound_pairstep_dag {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size ≤ 2 * k - 4 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact_dag (by omega) S hS
  exact ⟨c, hc, by omega⟩

/-- B1 with `n ≥ 3k`, gate-list model. -/
theorem triple_lower_bound_dag' {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k - 1 ≤ c.size := by
  obtain ⟨D, hD, hmono⟩ := c.exists_read_set
  exact triple_lower_bound_of_read_set hk hn S hS c.eval hc c.size D hD hmono

/-- **Lb2 range.** For `k ≥ 3` and `n ≥ 3k` the least number of gates of a monotone circuit over
the inputs of model 2 that is correct on all triples lies in `[k - 1, 2k - 4]`. -/
theorem triple_size_bounds' {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 2 * k - 4 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_pairstep hk S hS
  exact ⟨triple_lower_bound' hk hn S hS c hc, (hb.2 ⟨c', hc', rfl⟩).trans hs'⟩

/-- Lb2 range with the parity of `k`: `k - 1 ≤ Lb2 ≤ 2k - 5 + [k odd]`. -/
theorem triple_size_bounds_parity {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 2 * k - 5 + k % 2 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_pairstep_exact (by omega) S hS
  exact ⟨triple_lower_bound' hk hn S hS c hc, hs' ▸ hb.2 ⟨c', hc', rfl⟩⟩

/-- Lb2 range, gate-list model. -/
theorem triple_size_bounds_dag' {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 2 * k - 4 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_pairstep_dag hk S hS
  exact ⟨triple_lower_bound_dag' hk hn S hS c hc, (hb.2 ⟨c', hc', rfl⟩).trans hs'⟩

/-- **Lb2 at `k = 3`.** For `n ≥ 9` the least size of a monotone circuit over the inputs of
model 2 that is correct on all triples is `2`. -/
theorem triple_size_exact_three (S : Finset (Fin n)) (hS : S.card = 3) (hn : 9 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 2 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact (k := 3) (by norm_num) S hS
  refine ⟨⟨c, hc, by rw [hs]⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound' (k := 3) le_rfl (by omega) S hS c' hc'

/-- **Lb2 at `k = 4`.** For `n ≥ 12` the least size of a monotone circuit over the inputs of
model 2 that is correct on all triples is `3`. -/
theorem triple_size_exact_four (S : Finset (Fin n)) (hS : S.card = 4) (hn : 12 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 3 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact (k := 4) (by norm_num) S hS
  refine ⟨⟨c, hc, by rw [hs]⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound' (k := 4) (by norm_num) (by omega) S hS c' hc'

/-- Lb2 at `k = 3`, gate-list model. -/
theorem triple_size_exact_three_dag (S : Finset (Fin n)) (hS : S.card = 3) (hn : 9 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 2 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact_dag (k := 3) (by norm_num) S hS
  refine ⟨⟨c, hc, by rw [hs]⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound_dag' (k := 3) le_rfl (by omega) S hS c' hc'

/-- Lb2 at `k = 4`, gate-list model. -/
theorem triple_size_exact_four_dag (S : Finset (Fin n)) (hS : S.card = 4) (hn : 12 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 3 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact_dag (k := 4) (by norm_num) S hS
  refine ⟨⟨c, hc, by rw [hs]⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound_dag' (k := 4) (by norm_num) (by omega) S hS c' hc'

/-! ### The corollary (C): the glue excess -/

/-- Least values of the circuit sizes exist when some circuit has the property. -/
theorem exists_isLeast_size {P : Circ (Inp n) → Prop} (h : ∃ c, P c) :
    ∃ m, IsLeast {s : ℕ | ∃ c : Circ (Inp n), P c ∧ c.size = s} m := by
  obtain ⟨c, hc⟩ := h
  have hne : ({s : ℕ | ∃ c : Circ (Inp n), P c ∧ c.size = s} : Set ℕ).Nonempty :=
    ⟨c.size, c, hc, rfl⟩
  exact ⟨sInf _, Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩

/-- **C: sp406 corollary (excess).** For `k ≥ 3` and `n ≥ k ^ 2`, let `g`, `a`, `b` be the
least numbers of gates of monotone circuits over the inputs of model 2 that are correct on
both slices, on all pairs, on all triples. Then `g - a - b ≥ C(k,2) - 5k` (both sides with
truncated subtraction on `ℕ`). -/
theorem glue_excess {k : ℕ} (hk : 3 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {g a b : ℕ}
    (hg : IsLeast {s : ℕ | ∃ c : Circ (Inp n), Correct S c ∧ c.size = s} g)
    (ha : IsLeast {s : ℕ | ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = s} a)
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k.choose 2 - 5 * k ≤ g - a - b := by
  have hg' : g = k.choose 2 - 1 := hg.unique (glue_size_exact (by omega) hn S hS)
  obtain ⟨c₁, hc₁, hs₁⟩ := pair_upper_bound (by omega : 1 ≤ k) S hS
  obtain ⟨c₂, hc₂, hs₂⟩ := triple_upper_bound hk S hS
  have ha' : a ≤ c₁.size := ha.2 ⟨c₁, hc₁, rfl⟩
  have hb' : b ≤ c₂.size := hb.2 ⟨c₂, hc₂, rfl⟩
  omega

/-- C, the arithmetic alone: `C(k,2) - 1` minus the two upper bounds `⌈k/2⌉ - 1` (A2) and
`4k - 7` (B2) is at least `C(k,2) - 5k` (truncated subtraction on `ℕ`). -/
theorem glue_excess_arith {k : ℕ} (hk : 3 ≤ k) :
    k.choose 2 - 5 * k ≤ k.choose 2 - 1 - ((k + 1) / 2 - 1) - (4 * k - 7) := by
  omega

/-- C, with the least values shown to exist. -/
theorem glue_excess_exists {k : ℕ} (hk : 3 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ g a b : ℕ,
      IsLeast {s : ℕ | ∃ c : Circ (Inp n), Correct S c ∧ c.size = s} g ∧
      IsLeast {s : ℕ | ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = s} a ∧
      IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b ∧
      k.choose 2 - 5 * k ≤ g - a - b := by
  have hp : ∃ c : Circ (Inp n), PairCorrectFn S c.eval := by
    obtain ⟨c, hc, -⟩ := pair_upper_bound (by omega : 1 ≤ k) S hS
    exact ⟨c, hc⟩
  have ht : ∃ c : Circ (Inp n), TripleCorrectFn S c.eval := by
    obtain ⟨c, hc, -⟩ := triple_upper_bound hk S hS
    exact ⟨c, hc⟩
  obtain ⟨a, ha⟩ := exists_isLeast_size hp
  obtain ⟨b, hb⟩ := exists_isLeast_size ht
  have hg := glue_size_exact (by omega) hn S hS
  exact ⟨_, a, b, hg, ha, hb, glue_excess hk hn S hS hg ha hb⟩

/-- C, gate-list model. -/
theorem glue_excess_dag {k : ℕ} (hk : 3 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {g a b : ℕ}
    (hg : IsLeast {s : ℕ | ∃ c : Dag (Inp n), DagCorrect S c ∧ c.size = s} g)
    (ha : IsLeast {s : ℕ | ∃ c : Dag (Inp n), PairCorrectFn S c.eval ∧ c.size = s} a)
    (hb : IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k.choose 2 - 5 * k ≤ g - a - b := by
  have hg' : g = k.choose 2 - 1 := hg.unique (glue_size_exact_dag (by omega) hn S hS)
  obtain ⟨c₁, hc₁, hs₁⟩ := pair_upper_bound_dag (by omega : 1 ≤ k) S hS
  obtain ⟨c₂, hc₂, hs₂⟩ := triple_upper_bound_dag hk S hS
  have ha' : a ≤ c₁.size := ha.2 ⟨c₁, hc₁, rfl⟩
  have hb' : b ≤ c₂.size := hb.2 ⟨c₂, hc₂, rfl⟩
  omega


/-! ### Instances -/

/-- `k = 3`, `n = 30`: a circuit correct on triples has at least `2` gates. -/
example (S : Finset (Fin 30)) (hS : S.card = 3) (c : Circ (Inp 30))
    (hc : TripleCorrectFn S c.eval) : 2 ≤ c.size :=
  triple_lower_bound (k := 3) le_rfl (by norm_num) S hS c hc

/-- `k = 5`, `n = 12`: a circuit correct on pairs has at least `2` gates. -/
example (S : Finset (Fin 12)) (hS : S.card = 5) (c : Dag (Inp 12))
    (hc : PairCorrectFn S c.eval) : 2 ≤ c.size :=
  pair_lower_bound_dag (k := 5) (by norm_num) S hS c hc

/-! ## sp431: Lb2(k) ≥ k for k ≥ 5 (PROOF.md Theorem 1)

The proof of PROOF.md Sections 2–7, run in the gate-list model; straight-line programs go
through `Circ.toDag`. The used part of a circuit is given by `Dag.Reach` (`Dag.exists_used`).
Hansel's count (H3) is `kraft_list` / `kraft`; the covering walk (H2) is `Dag.walk`, where an
input `R_uv` acts on the test triples as the OR gate `y_u ∨ y_v` (`Inp.side`). Step (H4) is
replaced by the slot count `Dag.card_side_le` of the read-once circuit, which with the weight
count (`cover_tight`) gives `c_x ≤ 2` for every `x ∈ S`, so `k / 4 ≤ 1`. The equality case
at `k = 4` gives the structure of Theorem 2 (`triple_structure_dag`). -/

/-! ### Hansel's count (PROOF.md (H3)) -/

/-- **Hansel's count** (PROOF.md (H3)). Each `φ` of the list puts `x` on side `some true`, on
side `some false`, or on no side (`none`). If any two distinct elements of `U` are put on
opposite sides by some `φ`, then `∑_{x ∈ U} 2^(-c_x) ≤ 1`, where `c_x` is the number of `φ`
that put `x` on a side. -/
theorem kraft_list {α : Type} [DecidableEq α] :
    ∀ (L : List (α → Option Bool)) (U : Finset α),
      (∀ x ∈ U, ∀ z ∈ U, x ≠ z → ∃ φ ∈ L, ∃ b, φ x = some b ∧ φ z = some (!b)) →
      ∑ x ∈ U, (2⁻¹ : ℚ) ^ (L.countP fun φ => (φ x).isSome) ≤ 1
  | [], U, hsep => by
    have hU : U.card ≤ 1 := by
      rw [card_le_one]
      intro x hx z hz
      by_contra hne
      obtain ⟨φ, hφ, -⟩ := hsep x hx z hz hne
      simp at hφ
    simp only [List.countP_nil, pow_zero, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hU
  | φ₀ :: L, U, hsep => by
    have h1 := kraft_list L (U.filter fun x => φ₀ x ≠ some false) (by
      intro x hx z hz hne
      rw [mem_filter] at hx hz
      obtain ⟨φ, hφ, b, hb1, hb2⟩ := hsep x hx.1 z hz.1 hne
      rcases List.mem_cons.mp hφ with rfl | hφ
      · cases b
        · exact absurd hb1 hx.2
        · exact absurd hb2 hz.2
      · exact ⟨φ, hφ, b, hb1, hb2⟩)
    have h2 := kraft_list L (U.filter fun x => φ₀ x ≠ some true) (by
      intro x hx z hz hne
      rw [mem_filter] at hx hz
      obtain ⟨φ, hφ, b, hb1, hb2⟩ := hsep x hx.1 z hz.1 hne
      rcases List.mem_cons.mp hφ with rfl | hφ
      · cases b
        · exact absurd hb2 hz.2
        · exact absurd hb1 hx.2
      · exact ⟨φ, hφ, b, hb1, hb2⟩)
    have key : ∀ x ∈ U, (2⁻¹ : ℚ) ^ ((φ₀ :: L).countP fun φ => (φ x).isSome) =
        2⁻¹ * (if φ₀ x ≠ some false then (2⁻¹ : ℚ) ^ (L.countP fun φ => (φ x).isSome)
          else 0) +
        2⁻¹ * (if φ₀ x ≠ some true then (2⁻¹ : ℚ) ^ (L.countP fun φ => (φ x).isSome)
          else 0) := by
      intro x _
      rw [List.countP_cons]
      cases φ₀ x with
      | none =>
        simp
        ring
      | some b => cases b <;> simp [pow_succ] <;> ring
    rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, ← sum_filter]
    linarith
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_9

/-- Hansel's count for a family indexed by a finite set. -/
theorem kraft {α β : Type} [DecidableEq α] (I : Finset β) (φ : β → α → Option Bool)
    (U : Finset α)
    (hsep : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → ∃ i ∈ I, ∃ b, φ i x = some b ∧ φ i z = some (!b)) :
    ∑ x ∈ U, (2⁻¹ : ℚ) ^ (I.filter fun i => (φ i x).isSome).card ≤ 1 := by
  classical
  have h := kraft_list (I.toList.map φ) U (by
    intro x hx z hz hne
    obtain ⟨i, hi, b, h1, h2⟩ := hsep x hx z hz hne
    exact ⟨φ i, List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩, b, h1, h2⟩)
  have hc : ∀ x, ((I.toList.map φ).countP fun ψ => (ψ x).isSome) =
      (I.filter fun i => (φ i x).isSome).card := by
    intro x
    have h1 := (nodup_toList I).card_eq_countP (P := fun i => (φ i x).isSome = true)
    rw [toList_toFinset] at h1
    rw [h1, List.countP_map]
    simp [Function.comp_def]
  simpa only [hc] using h

private theorem wm__gh_jkivilin_7a0f616c_9 : True := trivial

theorem card_filter_disjSum {α β : Type} (s : Finset α) (t : Finset β) (p : α ⊕ β → Prop)
    [DecidablePred p] :
    ((s.disjSum t).filter p).card =
      (s.filter fun a => p (.inl a)).card + (t.filter fun b => p (.inr b)).card := by
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp

/-! ### The used part of a gate list (PROOF.md Step 0) -/

namespace Dag

variable {ι : Type}

/-- Operand `b` of gate `g` (`true`: left, `false`: right); the output wire if there is no
gate `g`. -/
def opnd (c : Dag ι) (g : ℕ) (b : Bool) : ι ⊕ ℕ :=
  if h : g < c.size then (if b then lift (c.left ⟨g, h⟩) else lift (c.right ⟨g, h⟩))
  else lift c.out

/-- Whether gate `g` is an AND gate (`true` if there is no gate `g`). -/
def gAnd (c : Dag ι) (g : ℕ) : Bool := if h : g < c.size then c.isAnd ⟨g, h⟩ else true

theorem wireValue_inr (c : Dag ι) (inp : ι → Bool) {g : ℕ} (h : g < c.size) :
    c.wireValue inp (.inr g) = Circ.gateVal (c.gAnd g) (c.wireValue inp (c.opnd g true))
      (c.wireValue inp (c.opnd g false)) := by
  simp [wireValue, gateValue_eq c inp h, opnd, gAnd, h]

theorem opnd_lt (c : Dag ι) {g j : ℕ} (h : g < c.size) (b : Bool)
    (hj : c.opnd g b = .inr j) : j < g := by
  unfold opnd at hj
  cases b
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hj
    exact lt_of_inr_eq_lift hj.symm
  · simp only [h, ↓reduceDIte, ↓reduceIte] at hj
    exact lt_of_inr_eq_lift hj.symm

/-- The wires the output depends on: the output wire, and the operands of every gate among
them. -/
inductive Reach (c : Dag ι) : ι ⊕ ℕ → Prop
  | out : Reach c (lift c.out)
  | step (g : ℕ) (h : g < c.size) (b : Bool) : Reach c (.inr g) → Reach c (c.opnd g b)

theorem Reach.lt {c : Dag ι} {w : ι ⊕ ℕ} (hw : Reach c w) {j : ℕ} (hj : w = .inr j) :
    j < c.size := by
  cases hw with
  | out => exact lt_of_inr_eq_lift hj.symm
  | step g hg b _ =>
    have := c.opnd_lt hg b hj
    omega

/-- **PROOF.md Step 0**, the used part of a gate list: a set `D` of inputs and a set `U` of
gates such that the output wire is among them, the operands of every gate of `U` are among
them, and every wire among them other than the output is an operand of a gate of `U`. -/
theorem exists_used (c : Dag ι) : ∃ (D : Finset ι) (U : Finset ℕ),
    (∀ g ∈ U, g < c.size) ∧ lift c.out ∈ D.disjSum U ∧
    (∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U) ∧
    (∀ w ∈ D.disjSum U, w = lift c.out ∨ ∃ g ∈ U, ∃ b, w = c.opnd g b) := by
  classical
  let A : Finset (ι ⊕ ℕ) := insert (lift c.out)
    ((range c.size ×ˢ (univ : Finset Bool)).image fun p => c.opnd p.1 p.2)
  have hA : ∀ w, Reach c w → w ∈ A := by
    intro w hw
    cases hw with
    | out => exact mem_insert_self _ _
    | step g hg b _ =>
      exact mem_insert_of_mem (mem_image.mpr
        ⟨(g, b), mem_product.mpr ⟨mem_range.mpr hg, mem_univ _⟩, rfl⟩)
  have hmem : ∀ w, Reach c w → w ∈ (A.filter (Reach c)).toLeft.disjSum
      ((range c.size).filter fun g => Reach c (.inr g)) := by
    intro w hw
    cases w with
    | inl a => exact inl_mem_disjSum.mpr (mem_toLeft.mpr (mem_filter.mpr ⟨hA _ hw, hw⟩))
    | inr j => exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_range.mpr (hw.lt rfl), hw⟩)
  have hreach : ∀ w ∈ (A.filter (Reach c)).toLeft.disjSum
      ((range c.size).filter fun g => Reach c (.inr g)), Reach c w := by
    intro w hw
    rcases mem_disjSum.mp hw with ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (mem_filter.mp (mem_toLeft.mp ha)).2
    · exact (mem_filter.mp hj).2
  refine ⟨(A.filter (Reach c)).toLeft, (range c.size).filter fun g => Reach c (.inr g),
    ?_, hmem _ Reach.out, ?_, ?_⟩
  · intro g hg
    exact mem_range.mp (mem_filter.mp hg).1
  · intro g hg b
    have hg' := mem_filter.mp hg
    exact hmem _ (Reach.step g (mem_range.mp hg'.1) b hg'.2)
  · intro w hw
    have hR := hreach w hw
    cases hR with
    | out => exact Or.inl rfl
    | step g hg b hR' => exact Or.inr ⟨g, mem_filter.mpr ⟨mem_range.mpr hg, hR'⟩, b, rfl⟩

/-- The output is monotone in the inputs of a closed set of wires (`D`, `U`). -/
theorem used_mono (c : Dag ι) {D : Finset ι} {U : Finset ℕ} (hU : ∀ g ∈ U, g < c.size)
    (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U) (inp inp' : ι → Bool)
    (h : ∀ a ∈ D, inp a = true → inp' a = true) :
    ∀ w ∈ D.disjSum U, c.wireValue inp w = true → c.wireValue inp' w = true := by
  have key : ∀ g, g ∈ U → c.wireValue inp (.inr g) = true →
      c.wireValue inp' (.inr g) = true := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro hg
      have hop : ∀ b, c.wireValue inp (c.opnd g b) = true →
          c.wireValue inp' (c.opnd g b) = true := by
        intro b
        rcases mem_disjSum.mp (hcl g hg b) with ⟨a, ha, he⟩ | ⟨j, hj, he⟩
        · rw [← he]
          exact h a ha
        · rw [← he]
          exact ih j (c.opnd_lt (hU g hg) b he.symm) hj
      rw [c.wireValue_inr inp (hU g hg), c.wireValue_inr inp' (hU g hg)]
      exact Circ.gateVal_mono (hop true) (hop false)
  intro w hw
  rcases mem_disjSum.mp hw with ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩
  · exact h a ha
  · exact key j hj

/-- **PROOF.md (0.1)**: the used gates `U` read at most `|U| + 1` inputs. -/
theorem card_used_le (c : Dag ι) {D : Finset ι} {U : Finset ℕ}
    (hmin : ∀ w ∈ D.disjSum U, w = lift c.out ∨ ∃ g ∈ U, ∃ b, w = c.opnd g b) :
    D.card ≤ U.card + 1 := by
  classical
  have hsub : D.disjSum U ⊆
      insert (lift c.out) ((U ×ˢ (univ : Finset Bool)).image fun p => c.opnd p.1 p.2) := by
    intro w hw
    rcases hmin w hw with rfl | ⟨g, hg, b, rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.mpr ⟨(g, b), mem_product.mpr ⟨hg, mem_univ _⟩, rfl⟩)
  have h1 := card_le_card hsub
  have h2 := card_insert_le (lift c.out)
    ((U ×ˢ (univ : Finset Bool)).image fun p => c.opnd p.1 p.2)
  have h3 := card_image_le (s := U ×ˢ (univ : Finset Bool)) (f := fun p => c.opnd p.1 p.2)
  rw [card_disjSum] at h1
  rw [card_product, card_univ, Fintype.card_bool] at h3
  omega

/-- The side of gate `g` under `inp` for Hansel's count: for an OR gate whose operands differ,
the value of its left operand; `none` otherwise. -/
def side (c : Dag ι) (inp : ι → Bool) (g : ℕ) : Option Bool :=
  if c.gAnd g = false ∧ c.wireValue inp (c.opnd g true) ≠ c.wireValue inp (c.opnd g false) then
    some (c.wireValue inp (c.opnd g true))
  else none

/-- **PROOF.md (H2)** for a gate list (Lemma K (K1)): a used wire that is `1` under `px` and
under `pz` and `0` under `pxz` leads, down through the used gates, to an OR gate of `U` that
puts the two points on opposite sides, or to an input of `D` in the same situation (which
`hin` turns into the property `R`). -/
theorem walk (c : Dag ι) {D : Finset ι} {U : Finset ℕ} (hU : ∀ g ∈ U, g < c.size)
    (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U) (px pz pxz : ι → Bool) (R : ι → Prop)
    (hin : ∀ a ∈ D, px a = true → pz a = true → pxz a = false → R a) :
    ∀ w ∈ D.disjSum U, c.wireValue px w = true → c.wireValue pz w = true →
      c.wireValue pxz w = false →
      (∃ a ∈ D, R a) ∨ ∃ g ∈ U, ∃ b, c.side px g = some b ∧ c.side pz g = some (!b) := by
  have key : ∀ g, g ∈ U → c.wireValue px (.inr g) = true → c.wireValue pz (.inr g) = true →
      c.wireValue pxz (.inr g) = false →
      (∃ a ∈ D, R a) ∨ ∃ g ∈ U, ∃ b, c.side px g = some b ∧ c.side pz g = some (!b) := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro hg h1 h2 h3
      have hop : ∀ b, c.wireValue px (c.opnd g b) = true →
          c.wireValue pz (c.opnd g b) = true → c.wireValue pxz (c.opnd g b) = false →
          (∃ a ∈ D, R a) ∨ ∃ g ∈ U, ∃ b, c.side px g = some b ∧ c.side pz g = some (!b) := by
        intro b
        rcases mem_disjSum.mp (hcl g hg b) with ⟨a, ha, he⟩ | ⟨j, hj, he⟩
        · rw [← he]
          exact fun e1 e2 e3 => Or.inl ⟨a, ha, hin a ha e1 e2 e3⟩
        · rw [← he]
          exact ih j (c.opnd_lt (hU g hg) b he.symm) hj
      rw [c.wireValue_inr _ (hU g hg)] at h1 h2 h3
      cases hga : c.gAnd g with
      | true =>
        simp only [hga, gateVal_true, Bool.and_eq_true, Bool.and_eq_false_iff] at h1 h2 h3
        rcases h3 with h3 | h3
        · exact hop true h1.1 h2.1 h3
        · exact hop false h1.2 h2.2 h3
      | false =>
        simp only [hga, gateVal_false, Bool.or_eq_true, Bool.or_eq_false_iff] at h1 h2 h3
        by_cases hl : c.wireValue px (c.opnd g true) = true ∧
            c.wireValue pz (c.opnd g true) = true
        · exact hop true hl.1 hl.2 h3.1
        by_cases hr : c.wireValue px (c.opnd g false) = true ∧
            c.wireValue pz (c.opnd g false) = true
        · exact hop false hr.1 hr.2 h3.2
        right
        refine ⟨g, hg, c.wireValue px (c.opnd g true), ?_⟩
        simp only [side, hga]
        revert h1 h2 hl hr
        generalize c.wireValue px (c.opnd g true) = lx
        generalize c.wireValue px (c.opnd g false) = rx
        generalize c.wireValue pz (c.opnd g true) = lz
        generalize c.wireValue pz (c.opnd g false) = rz
        cases lx <;> cases rx <;> cases lz <;> cases rz <;> simp
  intro w hw
  rcases mem_disjSum.mp hw with ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩
  · exact fun e1 e2 e3 => Or.inl ⟨a, ha, hin a ha e1 e2 e3⟩
  · exact key j hj

/-- **PROOF.md (H4)**, in the slot form of Lemma K (K2): if the used gates `U` read `|U| + 1`
inputs `D` (a read-once formula, PROOF.md (0.2)), then under any `inp` the number of gates of
`U` that put the point on a side is at most the number of inputs of `D` that are `0`. -/
theorem card_side_le (c : Dag ι) {D : Finset ι} {U : Finset ℕ} (hU : ∀ g ∈ U, g < c.size)
    (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U)
    (hmin : ∀ w ∈ D.disjSum U, w = lift c.out ∨ ∃ g ∈ U, ∃ b, w = c.opnd g b)
    (hcard : U.card + 1 ≤ D.card) (inp : ι → Bool) :
    (U.filter fun g => (c.side inp g).isSome).card ≤
      (D.filter fun a => inp a = false).card := by
  classical
  have hsub : D.disjSum U ⊆
      insert (lift c.out) ((U ×ˢ (univ : Finset Bool)).image fun p => c.opnd p.1 p.2) := by
    intro w hw
    rcases hmin w hw with rfl | ⟨g, hg, b, rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.mpr ⟨(g, b), mem_product.mpr ⟨hg, mem_univ _⟩, rfl⟩)
  have himg : (U ×ˢ (univ : Finset Bool)).image (fun p => c.opnd p.1 p.2) ⊆ D.disjSum U := by
    intro w hw
    obtain ⟨⟨g, b⟩, hp, rfl⟩ := mem_image.mp hw
    exact hcl g (mem_product.mp hp).1 b
  -- the operand map is injective on the slots of `U`: a read-once formula
  have hinj : Set.InjOn (fun p : ℕ × Bool => c.opnd p.1 p.2) ↑(U ×ˢ (univ : Finset Bool)) := by
    rw [← card_image_iff]
    apply le_antisymm card_image_le
    have h1 := card_le_card hsub
    have h2 := card_insert_le (lift c.out)
      ((U ×ˢ (univ : Finset Bool)).image fun p => c.opnd p.1 p.2)
    rw [card_disjSum] at h1
    rw [card_product, card_univ, Fintype.card_bool]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_10
    omega
  -- slots filled by a wire that is `0`, counted through the wires
  have hA : ((U ×ˢ (univ : Finset Bool)).filter
        fun p => c.wireValue inp (c.opnd p.1 p.2) = false).card ≤
      (D.filter fun a => inp a = false).card +
        (U.filter fun g => c.wireValue inp (.inr g) = false).card := by
    calc ((U ×ˢ (univ : Finset Bool)).filter
          fun p => c.wireValue inp (c.opnd p.1 p.2) = false).card
        = (((U ×ˢ (univ : Finset Bool)).filter
          fun p => c.wireValue inp (c.opnd p.1 p.2) = false).image
            fun p => c.opnd p.1 p.2).card :=
          (card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))).symm
      _ ≤ ((D.disjSum U).filter fun w => c.wireValue inp w = false).card := by
          apply card_le_card
          intro w hw
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
          rw [mem_filter] at hp ⊢
          exact ⟨himg (mem_image_of_mem _ hp.1), hp.2⟩
      _ = _ := by rw [card_filter_disjSum]; rfl
  -- the same slots, counted gate by gate
  have hB : (U.filter fun g => (c.side inp g).isSome).card +
      (U.filter fun g => c.wireValue inp (.inr g) = false).card ≤
      ((U ×ˢ (univ : Finset Bool)).filter
        fun p => c.wireValue inp (c.opnd p.1 p.2) = false).card := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib, sum_product]
    apply sum_le_sum
    intro g hg
    rw [Fintype.sum_bool, c.wireValue_inr inp (hU g hg)]
    dsimp only
    simp only [side]
    rcases Bool.eq_false_or_eq_true (c.gAnd g) with e0 | e0 <;>
    rcases Bool.eq_false_or_eq_true (c.wireValue inp (c.opnd g true)) with e1 | e1 <;>
    rcases Bool.eq_false_or_eq_true (c.wireValue inp (c.opnd g false)) with e2 | e2 <;>
    simp [e0, e1, e2, Circ.gateVal]
  omega

end Dag

/-! ### Inputs on the test triples -/

/-- An input other than `x_j` is `1` on every triple that avoids its vertices. -/
theorem Inp.val_of_disjoint (a : Inp n) (ha : ∀ j, a ≠ .x j) {p : Finset (Fin n)}
    (hp : p.card = 3) (hd : Disjoint p a.verts) : a.val p = true := by
  cases a with
  | x j => exact absurd rfl (ha j)
  | P j => exact P_triple j hp
  | Q j =>
    rw [Q_triple j hp]
    exact fun hj => disjoint_left.mp hd hj (by simp [Inp.verts])
  | T => exact T_triple hp
  | U j l h => exact U_triple h hp
  | R j l h =>
    rw [R_triple h hp]
    intro hsub
    exact disjoint_left.mp hd (hsub (mem_insert_self j {l})) (by simp [Inp.verts])
  | V j l h =>
    rw [V_triple h hp]
    simpa [Inp.verts] using hd

/-- An input other than `x_j` that mentions neither `w` nor `w'` and is `0` on `{x, w, w'}`
mentions `x`. -/
theorem Inp.mem_verts_of_val_false {a : Inp n} (ha : ∀ j, a ≠ .x j) {x w w' : Fin n}
    (hxw : x ≠ w) (hxw' : x ≠ w') (hww : w ≠ w') (hw : w ∉ a.verts) (hw' : w' ∉ a.verts)
    (h : a.val {x, w, w'} = false) : x ∈ a.verts := by
  by_contra hx
  have hd : Disjoint ({x, w, w'} : Finset (Fin n)) a.verts := by
    rw [disjoint_left]
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx
    · exact hw
    · exact hw'
  rw [Inp.val_of_disjoint a ha (card_eq_three.mpr ⟨x, w, w', hxw, hxw', hww, rfl⟩) hd] at h
  exact Bool.noConfusion h

/-- The sides of an input for Hansel's count. On the test triples `R_jl` with `j, l ∈ S` is
the OR gate `y_j ∨ y_l` (PROOF.md Section 6), which puts `j` on side `true` and `l` on side
`false`; the other inputs put no vertex on a side. -/
def Inp.side (S : Finset (Fin n)) : Inp n → Fin n → Option Bool
  | .x _, _ => none
  | .P _, _ => none
  | .Q _, _ => none
  | .T, _ => none
  | .U _ _ _, _ => none
  | .R j l _, v => if v = j ∧ l ∈ S then some true else if v = l ∧ j ∈ S then some false
      else none
  | .V _ _ _, _ => none

private theorem wm__gh_jkivilin_7a0f616c_10 : True := trivial

theorem Inp.mem_verts_of_side {S : Finset (Fin n)} {a : Inp n} {x : Fin n}
    (h : (a.side S x).isSome) : x ∈ a.verts := by
  cases a with
  | R j l hjl =>
    simp only [Inp.side] at h
    simp only [Inp.verts, mem_insert, mem_singleton]
    split_ifs at h with h1 h2
    · exact Or.inl h1.1
    · exact Or.inr h2.1
    · simp at h
  | x j => simp [Inp.side] at h
  | P j => simp [Inp.side] at h
  | Q j => simp [Inp.side] at h
  | T => simp [Inp.side] at h
  | U j l hjl => simp [Inp.side] at h
  | V j l hjl => simp [Inp.side] at h

/-- An input that puts `x` on a side is `1` on `{x, w, w'}` (it is `R_xl` or `R_lx`). -/
theorem Inp.val_of_side {S : Finset (Fin n)} {a : Inp n} {x w w' : Fin n} (hxw : x ≠ w)
    (hxw' : x ≠ w') (hww : w ≠ w') (hw : w ∉ a.verts) (hw' : w' ∉ a.verts)
    (h : (a.side S x).isSome) : a.val {x, w, w'} = true := by
  cases a with
  | R j l hjl =>
    rw [R_triple hjl (card_eq_three.mpr ⟨x, w, w', hxw, hxw', hww, rfl⟩)]
    intro hsub
    simp only [Inp.verts, mem_insert, mem_singleton, not_or] at hw hw'
    have hj := hsub (mem_insert_self j {l})
    have hl := hsub (mem_insert_of_mem (mem_singleton_self l))
    simp only [mem_insert, mem_singleton] at hj hl
    have hjx : j = x := by
      rcases hj with e | e | e
      · exact e
      · exact absurd e.symm hw.1
      · exact absurd e.symm hw'.1
    have hlx : l = x := by
      rcases hl with e | e | e
      · exact e
      · exact absurd e.symm hw.2
      · exact absurd e.symm hw'.2
    exact hjl.ne (hjx.trans hlx.symm)
  | x j => simp [Inp.side] at h
  | P j => simp [Inp.side] at h
  | Q j => simp [Inp.side] at h
  | T => simp [Inp.side] at h
  | U j l hjl => simp [Inp.side] at h
  | V j l hjl => simp [Inp.side] at h

/-- The end of the walk (H2) at an input (PROOF.md (H2), leaf case, and Section 6): an input
that mentions neither `w` nor `w'`, is `1` on `{x, w, w'}` and on `{z, w, w'}` and `0` on
`{x, z, w}` is `R_xz`, and it puts `x` and `z` on opposite sides. -/
theorem Inp.side_sep {S : Finset (Fin n)} {a : Inp n} {x z w w' : Fin n} (hx : x ∈ S)
    (hz : z ∈ S) (hxz : x ≠ z) (hw : w ∉ S) (hw' : w' ∉ S) (hww : w ≠ w')
    (hwa : w ∉ a.verts) (hwa' : w' ∉ a.verts) (h1 : a.val {x, w, w'} = true)
    (h2 : a.val {z, w, w'} = true) (h3 : a.val {x, z, w} = false) :
    ∃ b, a.side S x = some b ∧ a.side S z = some (!b) := by
  have hxw : x ≠ w := fun h => hw (h ▸ hx)
  have hxw' : x ≠ w' := fun h => hw' (h ▸ hx)
  have hzw : z ≠ w := fun h => hw (h ▸ hz)
  have hzw' : z ≠ w' := fun h => hw' (h ▸ hz)
  have c1 : ({x, w, w'} : Finset (Fin n)).card = 3 :=
    card_eq_three.mpr ⟨x, w, w', hxw, hxw', hww, rfl⟩
  have c2 : ({z, w, w'} : Finset (Fin n)).card = 3 :=
    card_eq_three.mpr ⟨z, w, w', hzw, hzw', hww, rfl⟩
  have c3 : ({x, z, w} : Finset (Fin n)).card = 3 :=
    card_eq_three.mpr ⟨x, z, w, hxz, hxw, hzw, rfl⟩
  cases a with
  | x j =>
    simp only [Inp.verts, mem_singleton] at hwa hwa'
    simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at h1 h2
    have hjx : j = x := by
      rcases h1 with e | e | e
      · exact e
      · exact absurd e.symm hwa
      · exact absurd e.symm hwa'
    have hjz : j = z := by
      rcases h2 with e | e | e
      · exact e
      · exact absurd e.symm hwa
      · exact absurd e.symm hwa'
    exact absurd (hjx.symm.trans hjz) hxz
  | P j =>
    rw [P_triple j c3] at h3
    exact Bool.noConfusion h3
  | Q j =>
    have e1 := (Q_triple j c1).mp h1
    have e2 := (Q_triple j c2).mp h2
    have e3 : j ∈ ({x, z, w} : Finset (Fin n)) := by
      by_contra hj
      rw [(Q_triple j c3).mpr hj] at h3
      exact Bool.noConfusion h3
    simp only [mem_insert, mem_singleton, not_or] at e1 e2 e3
    rcases e3 with e | e | e
    · exact (e1.1 e).elim
    · exact (e2.1 e).elim
    · exact (e1.2.1 e).elim
  | T =>
    rw [T_triple c3] at h3
    exact Bool.noConfusion h3
  | U j l hjl =>
    rw [U_triple hjl c3] at h3
    exact Bool.noConfusion h3
  | V j l hjl =>
    have e1 := (V_triple hjl c1).mp h1
    have e2 := (V_triple hjl c2).mp h2
    have e3 : ¬ Disjoint ({x, z, w} : Finset (Fin n)) {j, l} := by
      intro hd
      rw [(V_triple hjl c3).mpr hd] at h3
      exact Bool.noConfusion h3
    rw [not_disjoint_iff] at e3
    obtain ⟨u, hu1, hu2⟩ := e3
    simp only [mem_insert, mem_singleton] at hu1
    rcases hu1 with rfl | rfl | rfl
    · exact (disjoint_left.mp e1 (by simp) hu2).elim
    · exact (disjoint_left.mp e2 (by simp) hu2).elim
    · exact (disjoint_left.mp e1 (by simp) hu2).elim
  | R j l hjl =>
    have hsub : ({j, l} : Finset (Fin n)) ⊆ {x, z, w} := by
      by_contra hs
      rw [(R_triple hjl c3).mpr hs] at h3
      exact Bool.noConfusion h3
    simp only [Inp.verts, mem_insert, mem_singleton, not_or] at hwa
    have hj := hsub (mem_insert_self j {l})
    have hl := hsub (mem_insert_of_mem (mem_singleton_self l))
    simp only [mem_insert, mem_singleton] at hj hl
    have hj' : j = x ∨ j = z := by
      rcases hj with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e.symm hwa.1
    have hl' : l = x ∨ l = z := by
      rcases hl with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e.symm hwa.2
    rcases hj' with rfl | rfl <;> rcases hl' with rfl | rfl
    · exact absurd rfl hjl.ne
    · exact ⟨true, by simp [Inp.side, hz], by simp [Inp.side, hx, hz, Ne.symm hxz]⟩
    · exact ⟨false, by simp [Inp.side, hx, hz, hxz], by simp [Inp.side, hx]⟩
    · exact absurd rfl hjl.ne

/-! ### Steps 1–3 of PROOF.md -/

/-- **PROOF.md Step 1.** For `k ≥ 4` and `n ≥ 3k`, a function correct on triples and monotone
in a set `D` of at most `k` inputs leaves two vertices outside `S` that no input of `D`
mentions. -/
theorem exists_fresh_pair {k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (F : (Inp n → Bool) → Bool) (hc : TripleCorrectFn S F)
    (D : Finset (Inp n)) (hD : D.card ≤ k)
    (hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true) :
    ∃ w w' : Fin n, w ≠ w' ∧ w ∉ S ∧ w' ∉ S ∧ ∀ a ∈ D, w ∉ a.verts ∧ w' ∉ a.verts := by
  classical
  have hMcard : (D.biUnion Inp.verts).card ≤ D.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun a _ => a.card_verts_le)
  have hM : ∀ a ∈ D, ∀ v ∈ a.verts, v ∈ D.biUnion Inp.verts :=
    fun a ha v hv => mem_biUnion.mpr ⟨a, ha, hv⟩
  by_cases h2 : 2 ≤ (S ∩ D.biUnion Inp.verts).card
  · -- at least two vertices of `S` are mentioned: count
    have h1 := card_union_add_card_inter S (D.biUnion Inp.verts)
    have hcompl : 1 < ((S ∪ D.biUnion Inp.verts)ᶜ).card := by
      rw [card_compl, Fintype.card_fin]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_11
      omega
    obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.mp hcompl
    simp only [mem_compl, mem_union, not_or] at hw hw'
    exact ⟨w, w', hww, hw.1, hw'.1, fun a ha =>
      ⟨fun h => hw.2 (hM a ha w h), fun h => hw'.2 (hM a ha w' h)⟩⟩
  · -- at most one is: the good triple `{p₁, y, z}` against the bad triple `{p₁, p₂, p₃}`
    exfalso
    push Not at h2
    have h3 : 2 < (S \ D.biUnion Inp.verts).card := by
      have := card_sdiff_add_card_inter S (D.biUnion Inp.verts)
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := two_lt_card.mp h3
    rw [mem_sdiff] at hp₁ hp₂ hp₃
    have hX : (univ.filter fun j : Fin n => Inp.x j ∈ D).card ≤ D.card := by
      have hsub : (univ.filter fun j : Fin n => Inp.x j ∈ D).image Inp.x ⊆ D := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hj).2
      have hinj := card_image_of_injective (univ.filter fun j : Fin n => Inp.x j ∈ D)
        (fun i j (h : Inp.x i = Inp.x j) => Inp.x.inj h)
      have := card_le_card hsub
      omega
    have hcompl : 1 < ((S ∪ univ.filter fun j : Fin n => Inp.x j ∈ D)ᶜ).card := by
      have := card_union_le S (univ.filter fun j : Fin n => Inp.x j ∈ D)
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hcompl
    simp only [mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hy hz
    have hp₁y : p₁ ≠ y := fun h => hy.1 (h ▸ hp₁.1)
    have hp₁z : p₁ ≠ z := fun h => hz.1 (h ▸ hp₁.1)
    have hc3 : ({p₁, p₂, p₃} : Finset (Fin n)).card = 3 :=
      card_eq_three.mpr ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
    have hg : F (fun a => a.val {p₁, y, z}) = true := by
      rw [hc _ (card_eq_three.mpr ⟨p₁, y, z, hp₁y, hp₁z, hyz, rfl⟩)]
      have hsub : ({p₁, y, z} : Finset (Fin n)) ∩ S ⊆ {p₁} := by
        intro v hv
        simp only [mem_inter, mem_insert, mem_singleton] at hv ⊢
        rcases hv with ⟨rfl | rfl | rfl, hv⟩
        · rfl
        · exact absurd hv hy.1
        · exact absurd hv hz.1
      simpa using card_le_card hsub
    have hb : F (fun a => a.val {p₁, p₂, p₃}) = false := by
      rw [← Bool.not_eq_true, hc _ hc3]
      have hsub : ({p₁, p₂, p₃} : Finset (Fin n)) ⊆ S := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp₁.1
        · exact hp₂.1
        · exact hp₃.1
      rw [inter_eq_left.mpr hsub, hc3]
      omega
    obtain ⟨a, ha, hag, hab⟩ := exists_separating_input hmono hg hb
    by_cases hax : ∃ j, a = .x j
    · obtain ⟨j, rfl⟩ := hax
      simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at hag
      rcases hag with e | e | e
      · exact hp₁.2 (hM _ ha _ (by simp [Inp.verts, e]))
      · exact hy.2 (e ▸ ha)
      · exact hz.2 (e ▸ ha)
    · push Not at hax
      have hd : Disjoint ({p₁, p₂, p₃} : Finset (Fin n)) a.verts := by
        rw [disjoint_left]
        intro v hv hva
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp₁.2 (hM a ha _ hva)
        · exact hp₂.2 (hM a ha _ hva)
        · exact hp₃.2 (hM a ha _ hva)
      rw [Inp.val_of_disjoint a hax hc3 hd] at hab
      exact Bool.noConfusion hab

/-- **PROOF.md Step 2** (sp406; sp422 `hsep`): with `w, w'` fresh, every ordered pair `(i, v)`
of distinct vertices of `S` has a server: a read input that mentions `v`, is `1` on
`{i, w, w'}` and `0` on `{i, v, w}`. -/
theorem exists_server {S : Finset (Fin n)} {F : (Inp n → Bool) → Bool}
    (hc : TripleCorrectFn S F) {D : Finset (Inp n)}
    (hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true)
    {w w' : Fin n} (hww : w ≠ w') (hw : w ∉ S) (hw' : w' ∉ S)
    (hwD : ∀ a ∈ D, w ∉ a.verts ∧ w' ∉ a.verts) {i v : Fin n} (hi : i ∈ S) (hv : v ∈ S)
    (hiv : i ≠ v) :
    ∃ a ∈ D, v ∈ a.verts ∧ a.val {i, w, w'} = true ∧ a.val {i, v, w} = false := by
  have hiw : i ≠ w := fun h => hw (h ▸ hi)
  have hiw' : i ≠ w' := fun h => hw' (h ▸ hi)
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  have hg : F (fun a => a.val {i, w, w'}) = true := by
    rw [hc _ (card_eq_three.mpr ⟨i, w, w', hiw, hiw', hww, rfl⟩)]
    have hsub : ({i, w, w'} : Finset (Fin n)) ∩ S ⊆ {i} := by
      intro x hx
      simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
      rcases hx with ⟨rfl | rfl | rfl, hx⟩
      · rfl
      · exact absurd hx hw
      · exact absurd hx hw'
    simpa using card_le_card hsub
  have hb : F (fun a => a.val {i, v, w}) = false := by
    rw [← Bool.not_eq_true, hc _ (card_eq_three.mpr ⟨i, v, w, hiv, hiw, hvw, rfl⟩)]
    have hsub : ({i, v} : Finset (Fin n)) ⊆ {i, v, w} ∩ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_inter, mem_insert, mem_singleton]
      rcases hx with rfl | rfl
      · exact ⟨Or.inl rfl, hi⟩
      · exact ⟨Or.inr (Or.inl rfl), hv⟩
    have h1 := card_le_card hsub
    rw [card_pair hiv] at h1
    omega
  obtain ⟨a, ha, hag, hab⟩ := exists_separating_input hmono hg hb
  exact ⟨a, ha, Inp.mem_verts_of_sep_triple hiv hiw hiw' hvw hww (hwD a ha).1 (hwD a ha).2
    hag hab, hag, hab⟩

/-- **PROOF.md (3a)** (sp422 `hcov`): every `v ∈ S` lies in a read input with no other vertex
of `S`, or in two read inputs. -/
theorem triple_cover {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n)) (hS : S.card = k)
    (D : Finset (Inp n)) {w w' : Fin n} (hww : w ≠ w') (hw : w ∉ S) (hw' : w' ∉ S)
    (hwD : ∀ a ∈ D, w ∉ a.verts ∧ w' ∉ a.verts)
    (hsep : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D, v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false) :
    ∀ v ∈ S, (∃ a ∈ D, v ∈ a.verts ∧ (a.verts ∩ S).card = 1) ∨
      (∃ a₁ ∈ D, ∃ a₂ ∈ D, a₁ ≠ a₂ ∧ v ∈ a₁.verts ∧ v ∈ a₂.verts) := by
  classical
  have hneS : ∀ x ∈ S, ∀ y : Fin n, y ∉ S → x ≠ y := fun x hx y hy h => hy (h ▸ hx)
  intro v hv
  by_cases h2 : ∃ a₁ ∈ D, ∃ a₂ ∈ D, a₁ ≠ a₂ ∧ v ∈ a₁.verts ∧ v ∈ a₂.verts
  · exact Or.inr h2
  left
  have huniq : ∀ a₁ ∈ D, ∀ a₂ ∈ D, v ∈ a₁.verts → v ∈ a₂.verts → a₁ = a₂ := by
    intro a₁ h₁ a₂ h₂ hv₁ hv₂
    by_contra hne
    exact h2 ⟨a₁, h₁, a₂, h₂, hne, hv₁, hv₂⟩
  obtain ⟨i₀, hi₀, hi₀v⟩ := exists_mem_ne (show 1 < S.card by omega) v
  obtain ⟨a, ha, hva, -, -⟩ := hsep i₀ hi₀ v hv hi₀v
  refine ⟨a, ha, hva, ?_⟩
  have hEq : a.verts ∩ S = {v} := by
    ext x
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hxa, hxS⟩
      by_contra hxv
      have hne : ((S.erase v).erase x).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hxv, hxS⟩),
          card_erase_of_mem hv]
        omega
      obtain ⟨i', hi'⟩ := hne
      rw [mem_erase, mem_erase] at hi'
      obtain ⟨hi'x, hi'v, hi'S⟩ := hi'
      obtain ⟨b, hb, hvb, hgb, hbb⟩ := hsep x hxS v hv hxv
      obtain ⟨b', hb', hvb', -, hbb'⟩ := hsep i' hi'S v hv hi'v
      have e1 : b = a := huniq b hb a ha hvb hva
      have e2 : b' = a := huniq b' hb' a ha hvb' hva
      rw [e1] at hgb hbb
      rw [e2] at hbb'
      exact Inp.not_mem_verts_of_sep_triple_two (Ne.symm hi'x) hxv hi'v
        (hneS x hxS w hw) (hneS x hxS w' hw') (hneS i' hi'S w hw)
        (hneS v hv w hw) (hneS v hv w' hw') hww (hwD a ha).1 (hwD a ha).2
        hgb hbb hbb' hxa
    · rintro rfl
      exact ⟨hva, hv⟩
  rw [hEq, card_singleton]

/-- **PROOF.md (3b)**, the weight count of `card_le_of_cover` with its equality case: if also
`|D| ≤ |S|`, then `|D| = |S|` (E1), every `E a` (`a ∈ D`) meets `S` (E2), every `v ∈ S` lies in
at most two `E a` (from (E3)), and an `E a` with `E a ∩ S = {v}` is the only one containing
`v` (from (E3)). -/
theorem cover_tight {α β : Type} [DecidableEq β] (S : Finset β) (D : Finset α)
    (E : α → Finset β) (hE : ∀ a, (E a).card ≤ 2)
    (hcov : ∀ v ∈ S, (∃ a ∈ D, v ∈ E a ∧ (E a ∩ S).card = 1) ∨
      (∃ a₁ ∈ D, ∃ a₂ ∈ D, a₁ ≠ a₂ ∧ v ∈ E a₁ ∧ v ∈ E a₂))
    (hD : D.card ≤ S.card) :
    S.card ≤ D.card ∧ (∀ a ∈ D, (E a ∩ S).Nonempty) ∧
      (∀ v ∈ S, (D.filter fun a => v ∈ E a).card ≤ 2) ∧
      (∀ v ∈ S, ∀ a ∈ D, v ∈ E a → (E a ∩ S).card = 1 → ∀ a' ∈ D, v ∈ E a' → a' = a) := by
  classical
  let f : α → β → ℕ := fun a v => if v ∈ E a then 2 / (E a ∩ S).card else 0
  have hge : ∀ v ∈ S, ∀ a, v ∈ E a → 1 ≤ f a v := by
    intro v hv a hva
    have hc1 : 1 ≤ (E a ∩ S).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hva, hv⟩⟩
    have hc2 : (E a ∩ S).card ≤ 2 := (card_le_card inter_subset_left).trans (hE a)
    have hc : (E a ∩ S).card = 1 ∨ (E a ∩ S).card = 2 := by omega
    simp only [f, hva, ↓reduceIte]
    rcases hc with hc | hc <;> simp [hc]
  have hlow : ∀ v ∈ S, 2 ≤ ∑ a ∈ D, f a v := by
    intro v hv
    rcases hcov v hv with ⟨a, ha, hva, h1⟩ | ⟨a₁, ha₁, a₂, ha₂, hne, hv₁, hv₂⟩
    · have h2 : f a v = 2 := by simp [f, hva, h1]
      calc 2 = f a v := h2.symm
        _ ≤ ∑ a ∈ D, f a v :=
          single_le_sum (f := fun a => f a v) (fun _ _ => Nat.zero_le _) ha
    · have hsub : ({a₁, a₂} : Finset α) ⊆ D := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha₁
        · exact ha₂
      have h1 : f a₁ v + f a₂ v ≤ ∑ a ∈ D, f a v :=
        calc f a₁ v + f a₂ v = ∑ a ∈ {a₁, a₂}, f a v :=
              (sum_pair (f := fun a => f a v) hne).symm
          _ ≤ ∑ a ∈ D, f a v := sum_le_sum_of_subset (f := fun a => f a v) hsub
      have h2 := hge v hv a₁ hv₁
      have h3 := hge v hv a₂ hv₂
      omega
  have hup : ∀ a ∈ D, ∑ v ∈ S, f a v ≤ 2 := by
    intro a _
    have h1 : ∑ v ∈ S, f a v = (S ∩ E a).card * (2 / (E a ∩ S).card) := by
      simp only [f]
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
    rw [h1, inter_comm]
    exact Nat.mul_div_le 2 _
  have hT1 : ∑ _v ∈ S, 2 ≤ ∑ v ∈ S, ∑ a ∈ D, f a v := sum_le_sum hlow
  have hT2 : ∑ a ∈ D, ∑ v ∈ S, f a v ≤ ∑ _a ∈ D, 2 := sum_le_sum hup
  have hcomm : ∑ v ∈ S, ∑ a ∈ D, f a v = ∑ a ∈ D, ∑ v ∈ S, f a v := sum_comm
  simp only [sum_const, smul_eq_mul] at hT1 hT2
  have hrv : ∀ v ∈ S, ∑ a ∈ D, f a v ≤ 2 := by
    intro v hv
    have h1 : (∑ a ∈ D, f a v) + ∑ u ∈ S.erase v, ∑ a ∈ D, f a u =
        ∑ u ∈ S, ∑ a ∈ D, f a u := add_sum_erase S (fun u => ∑ a ∈ D, f a u) hv
    have h2 : ∑ _u ∈ S.erase v, 2 ≤ ∑ u ∈ S.erase v, ∑ a ∈ D, f a u :=
      sum_le_sum fun u hu => hlow u (mem_of_mem_erase hu)
    simp only [sum_const, smul_eq_mul] at h2
    have h3 := card_erase_of_mem hv
    have h4 : 1 ≤ S.card := card_pos.mpr ⟨v, hv⟩
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro a₀ ha₀
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hz : ∑ v ∈ S, f a₀ v = 0 := by
      apply sum_eq_zero
      intro v hv
      have hva : v ∉ E a₀ := fun h => by
        have h' : v ∈ E a₀ ∩ S := mem_inter.mpr ⟨h, hv⟩
        rw [hne] at h'
        simp at h'
      simp [f, hva]
    have h1 : (∑ v ∈ S, f a₀ v) + ∑ a ∈ D.erase a₀, ∑ v ∈ S, f a v =
        ∑ a ∈ D, ∑ v ∈ S, f a v := add_sum_erase D (fun a => ∑ v ∈ S, f a v) ha₀
    have h2 : ∑ a ∈ D.erase a₀, ∑ v ∈ S, f a v ≤ ∑ _a ∈ D.erase a₀, 2 :=
      sum_le_sum fun a ha => hup a (mem_of_mem_erase ha)
    simp only [sum_const, smul_eq_mul] at h2
    have h3 := card_erase_of_mem ha₀
    have h4 : 1 ≤ D.card := card_pos.mpr ⟨a₀, ha₀⟩
    omega
  · intro v hv
    calc (D.filter fun a => v ∈ E a).card = ∑ _a ∈ D.filter (fun a => v ∈ E a), 1 := by
          rw [card_eq_sum_ones]
      _ ≤ ∑ a ∈ D.filter (fun a => v ∈ E a), f a v :=
          sum_le_sum fun a ha => hge v hv a (mem_filter.mp ha).2
      _ ≤ ∑ a ∈ D, f a v :=
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_12
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 := hrv v hv
  · intro v hv a ha hva h1 a' ha' hva'
    by_contra hne
    have h2 : f a v = 2 := by simp [f, hva, h1]
    have h3 := hge v hv a' hva'
    have hsub : ({a, a'} : Finset α) ⊆ D := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact ha'
    have h4 : f a v + f a' v ≤ ∑ x ∈ D, f x v :=
      calc f a v + f a' v = ∑ x ∈ {a, a'}, f x v :=
            (sum_pair (f := fun x => f x v) (Ne.symm hne)).symm
        _ ≤ ∑ x ∈ D, f x v := sum_le_sum_of_subset (f := fun x => f x v) hsub
    have h5 := hrv v hv
    omega

/-- In the equality case no input `x_j` is read (part of PROOF.md (3c)): an `x_j` mentioning no
vertex of `S` contradicts (E2); for `j ∈ S`, `x_j` gives weight `2` to `j` and is no server, so
`j` would receive at least `3`. -/
theorem no_x_input {S : Finset (Fin n)} {D : Finset (Inp n)} (hS2 : 2 ≤ S.card)
    {w w' : Fin n} (hw : w ∉ S) (hw' : w' ∉ S)
    (hsep : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D, v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false)
    (hne : ∀ a ∈ D, (a.verts ∩ S).Nonempty)
    (huniq : ∀ v ∈ S, ∀ a ∈ D, v ∈ a.verts → (a.verts ∩ S).card = 1 →
      ∀ a' ∈ D, v ∈ a'.verts → a' = a) :
    ∀ a ∈ D, ∀ j, a ≠ .x j := by
  intro a ha j haj
  subst haj
  have hjS : j ∈ S := by
    obtain ⟨v, hv⟩ := hne _ ha
    simp only [Inp.verts, mem_inter, mem_singleton] at hv
    exact hv.1 ▸ hv.2
  obtain ⟨i, hi, hij⟩ := exists_mem_ne (show 1 < S.card by omega) j
  obtain ⟨b, hb, hjb, hbg, -⟩ := hsep i hi j hjS hij
  have h1 : (Inp.x j).verts ∩ S = {j} := by
    ext u
    simp only [Inp.verts, mem_inter, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, hjS⟩
  have hbx := huniq j hjS (.x j) ha (mem_singleton_self j) (by rw [h1, card_singleton]) b hb hjb
  subst hbx
  simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at hbg
  rcases hbg with e | e | e
  · exact hij e.symm
  · exact hw (e ▸ hjS)
  · exact hw' (e ▸ hjS)

/-! ### Theorems 1 and 2 -/

/-- The family of sides of Hansel's count on the test triples `{x, w, w'}`: the inputs
(`Inp.side`) and the gates (`Dag.side`) of the circuit. -/
def famSide (S : Finset (Fin n)) (c : Dag (Inp n)) (w w' : Fin n) :
    Inp n ⊕ ℕ → Fin n → Option Bool
  | .inl a, x => a.side S x
  | .inr g, x => c.side (fun a => a.val {x, w, w'}) g

/-- **sp431, Theorem 2 (PROOF.md) without part (c), gate-list model.** For `k ≥ 4` and
`n ≥ 3k`, a correct circuit with fewer than `k` gates exists only for `k = 4`. It then has
`k - 1` gates, its output depends only on a set `D` of `k` inputs, every input of `D` is an `R`
or a `V` input on a pair inside `S`, and every vertex of `S` lies in exactly two of them
(`A = ∅`, `B = S`). -/
theorem triple_structure_dag {k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) (hlt : c.size < k) :
    k = 4 ∧ c.size = k - 1 ∧ ∃ D : Finset (Inp n),
      (∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = inp' a) → c.eval inp = c.eval inp') ∧
      D.card = k ∧
      (∀ a ∈ D, ∃ j l, ∃ h : j < l, (a = .R j l h ∨ a = .V j l h) ∧ j ∈ S ∧ l ∈ S) ∧
      (∀ v ∈ S, (D.filter fun a => v ∈ a.verts).card = 2) := by
  classical
  -- Step 0: the used part reads at most `|U| + 1 ≤ k` inputs
  obtain ⟨D, U, hU, hout, hcl, hmin⟩ := c.exists_used
  have hUs : U.card ≤ c.size := by
    have h := card_le_card (show U ⊆ range c.size from fun g hg => mem_range.mpr (hU g hg))
    rwa [card_range] at h
  have hDU := c.card_used_le hmin
  have hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      c.eval inp = true → c.eval inp' = true :=
    fun inp inp' h => c.used_mono hU hcl inp inp' h _ hout
  -- Step 1: two fresh vertices
  obtain ⟨w, w', hww, hw, hw', hwD⟩ :=
    exists_fresh_pair (by omega) hn S hS c.eval hc D (by omega) hmono
  -- Step 2: servers; Step 3: the weight count and its equality case
  have hsrv : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D, v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false :=
    fun i hi v hv hiv => exists_server hc hmono hww hw hw' hwD hi hv hiv
  have hcov := triple_cover (by omega) S hS D hww hw hw' hwD hsrv
  obtain ⟨hSD, hne, hDv, huniq⟩ :=
    cover_tight S D Inp.verts Inp.card_verts_le hcov (by omega)
  have hnox := no_x_input (by omega) hw hw' hsrv hne huniq
  have hRO : U.card + 1 ≤ D.card := by omega
  have hneS : ∀ x ∈ S, x ≠ w ∧ x ≠ w' :=
    fun x hx => ⟨fun h => hw (h ▸ hx), fun h => hw' (h ▸ hx)⟩
  have hgood : ∀ x ∈ S, c.eval (fun a => a.val {x, w, w'}) = true := by
    intro x hx
    rw [hc _ (card_eq_three.mpr ⟨x, w, w', (hneS x hx).1, (hneS x hx).2, hww, rfl⟩)]
    have hsub : ({x, w, w'} : Finset (Fin n)) ∩ S ⊆ {x} := by
      intro v hv
      simp only [mem_inter, mem_insert, mem_singleton] at hv ⊢
      rcases hv with ⟨rfl | rfl | rfl, hv⟩
      · rfl
      · exact absurd hv hw
      · exact absurd hv hw'
    simpa using card_le_card hsub
  -- (H2): any two vertices of `S` are put on opposite sides
  have hsep : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ∃ i ∈ D.disjSum U, ∃ b,
      famSide S c w w' i x = some b ∧ famSide S c w w' i z = some (!b) := by
    intro x hx z hz hxz
    have h3 : c.eval (fun a => a.val {x, z, w}) = false := by
      rw [← Bool.not_eq_true,
        hc _ (card_eq_three.mpr ⟨x, z, w, hxz, (hneS x hx).1, (hneS z hz).1, rfl⟩)]
      have hsub : ({x, z} : Finset (Fin n)) ⊆ {x, z, w} ∩ S := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        simp only [mem_inter, mem_insert, mem_singleton]
        rcases hv with rfl | rfl
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr (Or.inl rfl), hz⟩
      have h := card_le_card hsub
      rw [card_pair hxz] at h
      omega
    rcases c.walk hU hcl (fun a => a.val {x, w, w'}) (fun a => a.val {z, w, w'})
        (fun a => a.val {x, z, w}) (fun a => ∃ b, a.side S x = some b ∧ a.side S z = some (!b))
        (fun a ha e1 e2 e3 =>
          Inp.side_sep hx hz hxz hw hw' hww (hwD a ha).1 (hwD a ha).2 e1 e2 e3)
        _ hout (hgood x hx) (hgood z hz) h3 with ⟨a, ha, b, hb1, hb2⟩ | ⟨g, hg, b, hb1, hb2⟩
    · exact ⟨.inl a, inl_mem_disjSum.mpr ha, b, hb1, hb2⟩
    · exact ⟨.inr g, inr_mem_disjSum.mpr hg, b, hb1, hb2⟩
  -- (H4) for the read-once circuit: `c_x ≤ |D_x| ≤ 2`, with the equality case
  have hcx : ∀ x ∈ S,
      ((D.disjSum U).filter fun i => (famSide S c w w' i x).isSome).card ≤
        (D.filter fun a => x ∈ a.verts).card ∧
      (((D.disjSum U).filter fun i => (famSide S c w w' i x).isSome).card =
          (D.filter fun a => x ∈ a.verts).card →
        ∀ a ∈ D, x ∈ a.verts → (a.side S x).isSome ∨ a.val {x, w, w'} = false) := by
    intro x hx
    have hxw := hneS x hx
    have hG : (U.filter fun g => (c.side (fun a => a.val {x, w, w'}) g).isSome).card ≤
        (D.filter fun a => a.val {x, w, w'} = false).card :=
      c.card_side_le hU hcl hmin hRO (fun a => a.val {x, w, w'})
    have hsub : (D.filter fun a => (a.side S x).isSome) ∪
        (D.filter fun a => a.val {x, w, w'} = false) ⊆ D.filter fun a => x ∈ a.verts := by
      intro a ha
      simp only [mem_union, mem_filter] at ha ⊢
      rcases ha with ⟨ha, h⟩ | ⟨ha, h⟩
      · exact ⟨ha, Inp.mem_verts_of_side h⟩
      · exact ⟨ha, Inp.mem_verts_of_val_false (hnox a ha) hxw.1 hxw.2 hww
          (hwD a ha).1 (hwD a ha).2 h⟩
    have hdisj : Disjoint (D.filter fun a => (a.side S x).isSome)
        (D.filter fun a => a.val {x, w, w'} = false) := by
      rw [disjoint_filter]
      intro a ha e1 e2
      rw [Inp.val_of_side hxw.1 hxw.2 hww (hwD a ha).1 (hwD a ha).2 e1] at e2
      exact Bool.noConfusion e2
    have hun := card_union_of_disjoint hdisj
    have hle := card_le_card hsub
    have e : ((D.disjSum U).filter fun i => (famSide S c w w' i x).isSome).card =
        (D.filter fun a => (a.side S x).isSome).card +
          (U.filter fun g => (c.side (fun a => a.val {x, w, w'}) g).isSome).card :=
      card_filter_disjSum _ _ _
    refine ⟨by omega, fun heq a ha hxa => ?_⟩
    have hEq := eq_of_subset_of_card_le hsub (by omega)
    have hmem : a ∈ (D.filter fun a => (a.side S x).isSome) ∪
        (D.filter fun a => a.val {x, w, w'} = false) := by
      rw [hEq]
      exact mem_filter.mpr ⟨ha, hxa⟩
    simp only [mem_union, mem_filter] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  -- (H3): Hansel's count, so `k / 4 ≤ 1`
  have hK := kraft (D.disjSum U) (famSide S c w w') S hsep
  have hlow : ∑ _x ∈ S, (2⁻¹ : ℚ) ^ 2 ≤
      ∑ x ∈ S, (2⁻¹ : ℚ) ^ ((D.disjSum U).filter fun i => (famSide S c w w' i x).isSome).card :=
    sum_le_sum fun x hx => pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((hcx x hx).1.trans (hDv x hx))
  rw [sum_const, hS, nsmul_eq_mul] at hlow
  have h4 : (k : ℚ) ≤ 4 := by linarith
  have hk4 : k = 4 := by
    have h5 : k ≤ 4 := by exact_mod_cast h4
    omega
  -- equality in Hansel's count: `c_x = |D_x| = 2` for every `x ∈ S`
  have hc2 : ∀ x ∈ S,
      ((D.disjSum U).filter fun i => (famSide S c w w' i x).isSome).card = 2 := by
    intro x hx
    by_contra hne2
    have h1 : ((D.disjSum U).filter fun i => (famSide S c w w' i x).isSome).card ≤ 1 := by
      have := (hcx x hx).1.trans (hDv x hx)
      omega
    have hlow' : ∑ y ∈ S, ((2⁻¹ : ℚ) ^ 2 + if y = x then (2⁻¹ : ℚ) ^ 2 else 0) ≤
        ∑ y ∈ S,
          (2⁻¹ : ℚ) ^ ((D.disjSum U).filter fun i => (famSide S c w w' i y).isSome).card := by
      apply sum_le_sum
      intro y hy
      split_ifs with hyx
      · subst hyx
        calc (2⁻¹ : ℚ) ^ 2 + (2⁻¹ : ℚ) ^ 2 = (2⁻¹ : ℚ) ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      · rw [add_zero]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((hcx y hy).1.trans (hDv y hy))
    have hL : ∑ y ∈ S, ((2⁻¹ : ℚ) ^ 2 + if y = x then (2⁻¹ : ℚ) ^ 2 else 0) = 5 / 4 := by
      rw [sum_add_distrib, sum_const, hS, hk4, sum_ite_eq']
      norm_num [hx]
    linarith
  have hDx2 : ∀ x ∈ S, (D.filter fun a => x ∈ a.verts).card = 2 := by
    intro x hx
    have := (hcx x hx).1
    have := hDv x hx
    have := hc2 x hx
    omega
  have hside : ∀ x ∈ S, ∀ a ∈ D, x ∈ a.verts → (a.side S x).isSome ∨ a.val {x, w, w'} = false :=
    fun x hx => (hcx x hx).2 (by rw [hc2 x hx, hDx2 x hx])
  -- double counting: every read input has both vertices in `S`
  have hDcard : D.card = 4 := by omega
  have hdc : ∑ x ∈ S, (D.filter fun a => x ∈ a.verts).card =
      ∑ a ∈ D, (S.filter fun x => x ∈ a.verts).card := by
    simp only [card_filter]
    exact sum_comm
  have hsubv : ∀ a : Inp n, (S.filter fun x => x ∈ a.verts) ⊆ a.verts :=
    fun a x hx => (mem_filter.mp hx).2
  have hle2 : ∀ a ∈ D, (S.filter fun x => x ∈ a.verts).card ≤ 2 :=
    fun a _ => (card_le_card (hsubv a)).trans (Inp.card_verts_le a)
  have hall : ∀ a ∈ D, (S.filter fun x => x ∈ a.verts).card = 2 := by
    refine (sum_eq_sum_iff_of_le hle2).mp ?_
    rw [← hdc, sum_congr rfl hDx2]
    simp [hS, hDcard, hk4]
  refine ⟨hk4, by omega, D, ?_, by omega, ?_, hDx2⟩
  · intro inp inp' h
    have h1 := hmono inp inp' fun a ha e => by rw [← h a ha]; exact e
    have h2 := hmono inp' inp fun a ha e => by rw [h a ha]; exact e
    exact Bool.eq_iff_iff.mpr ⟨h1, h2⟩
  · intro a ha
    have hf := hall a ha
    have heq := eq_of_subset_of_card_le (hsubv a) (by rw [hf]; exact Inp.card_verts_le a)
    have hvS : a.verts ⊆ S := by
      intro x hx
      rw [← heq] at hx
      exact (mem_filter.mp hx).1
    have hvc : a.verts.card = 2 := by rw [← heq, hf]
    cases a with
    | x j => simp [Inp.verts] at hvc
    | P j => simp [Inp.verts] at hvc
    | Q j => simp [Inp.verts] at hvc
    | T => simp [Inp.verts] at hvc
    | U j l h =>
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_13
      exfalso
      have hj : j ∈ S := hvS (by simp [Inp.verts])
      rcases hside j hj _ ha (by simp [Inp.verts]) with h' | h'
      · simp [Inp.side] at h'
      · have hwv := (hwD _ ha).1
        simp only [Inp.verts, mem_insert, mem_singleton, not_or] at hwv
        have hw1 : w ∈ ({j, w, w'} : Finset (Fin n)) \ {j, l} := by
          simp [hwv.1, hwv.2]
        have hval : Inp.val (.U j l h) {j, w, w'} = true := by
          simp only [Inp.val, thr, decide_eq_true_eq]
          exact card_pos.mpr ⟨w, hw1⟩
        rw [hval] at h'
        exact Bool.noConfusion h'
    | R j l h => exact ⟨j, l, h, Or.inl rfl, hvS (by simp [Inp.verts]), hvS (by simp [Inp.verts])⟩
    | V j l h => exact ⟨j, l, h, Or.inr rfl, hvS (by simp [Inp.verts]), hvS (by simp [Inp.verts])⟩

/-- **sp431, Theorem 1 (PROOF.md), gate-list model.** For `k ≥ 5` and `n ≥ 3k`, a monotone
circuit over the inputs of model 2 that is correct on all triples has at least `k` gates. -/
theorem triple_lower_bound_k_dag {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) : k ≤ c.size := by
  by_contra hlt
  push Not at hlt
  have h := (triple_structure_dag (by omega) hn S hS c hc hlt).1
  omega

/-- **sp431, Theorem 2 (PROOF.md) at `k = 4` without part (c).** For `n ≥ 12` and `|S| = 4`,
a correct circuit with at most 3 gates has exactly 3; its output depends only on 4 inputs, each
an `R` or a `V` input on a pair inside `S`, and every vertex of `S` lies in exactly two of them. -/
theorem triple_structure_four (hn : 12 ≤ n) (S : Finset (Fin n)) (hS : S.card = 4)
    (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) (hs : c.size ≤ 3) :
    c.size = 3 ∧ ∃ D : Finset (Inp n),
      (∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = inp' a) → c.eval inp = c.eval inp') ∧
      D.card = 4 ∧
      (∀ a ∈ D, ∃ j l, ∃ h : j < l, (a = .R j l h ∨ a = .V j l h) ∧ j ∈ S ∧ l ∈ S) ∧
      (∀ v ∈ S, (D.filter fun a => v ∈ a.verts).card = 2) := by
  obtain ⟨-, h3, D, h⟩ := triple_structure_dag le_rfl (by omega) S hS c.toDag
    (by rw [Circ.toDag_eval]; exact hc) (by rw [Circ.toDag_size]; omega)
  rw [Circ.toDag_size] at h3
  refine ⟨h3, D, fun inp inp' hD => ?_, h.2⟩
  rw [← Circ.toDag_eval]
  exact h.1 inp inp' hD

/-- **sp431, Theorem 1 (PROOF.md).** For `k ≥ 5` and `n ≥ 3k`, a monotone circuit over the
inputs of model 2 that is correct on all triples has at least `k` gates. -/
theorem triple_lower_bound_k {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) : k ≤ c.size := by
  have h := triple_lower_bound_k_dag hk hn S hS c.toDag (by rw [Circ.toDag_eval]; exact hc)
  rwa [Circ.toDag_size] at h

/-- **Lb2 range for `k ≥ 5`.** For `k ≥ 5` and `n ≥ 3k` the least size of a monotone circuit
over the inputs of model 2 that is correct on all triples lies in `[k, 2k - 5 + k % 2]`. -/
theorem triple_size_bounds_k {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k ≤ b ∧ b ≤ 2 * k - 5 + k % 2 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_pairstep_exact (by omega) S hS
  exact ⟨triple_lower_bound_k hk hn S hS c hc, hs' ▸ hb.2 ⟨c', hc', rfl⟩⟩

/-- Lb2 range for `k ≥ 5`, gate-list model. -/
theorem triple_size_bounds_k_dag {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k ≤ b ∧ b ≤ 2 * k - 5 + k % 2 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_pairstep_exact_dag (by omega) S hS
  exact ⟨triple_lower_bound_k_dag hk hn S hS c hc, hs' ▸ hb.2 ⟨c', hc', rfl⟩⟩

/-! ### Lb2(5) = 5: sp424's 5-gate circuit -/

/-- sp424's circuit for `k = 5`: `(V₀₃ ∨ V₁₄) ∧ (V₀₄ ∨ V₂₃) ∧ (V₁₃ ∨ V₂₄)`, five gates. A
clause `V_p ∨ V_q` with disjoint `p`, `q` is `0` exactly on the triples that meet both; the
three clauses cover the ten pairs of `S`. -/
def fiveCircuit (v₀ v₁ v₂ v₃ v₄ : Fin n) : Circ (Inp n) :=
  .gate false (Vpair v₀ v₃) (Vpair v₁ v₄)
    (.gate false (some (Vpair v₀ v₄)) (some (Vpair v₂ v₃))
      (.gate true (some none) none
        (.gate false (some (some (some (Vpair v₁ v₃)))) (some (some (some (Vpair v₂ v₄))))
          (.gate true (some none) none (.out none)))))

private theorem wm__gh_jkivilin_7a0f616c_13 : True := trivial

theorem fiveCircuit_size (v₀ v₁ v₂ v₃ v₄ : Fin n) :
    (fiveCircuit v₀ v₁ v₂ v₃ v₄).size = 5 := rfl

theorem fiveCircuit_eval {v₀ v₁ v₂ v₃ v₄ : Fin n} (hL : [v₀, v₁, v₂, v₃, v₄].Nodup)
    {t : Finset (Fin n)} (ht : t.card = 3) :
    (fiveCircuit v₀ v₁ v₂ v₃ v₄).eval (fun a => a.val t) = true ↔
      AtMostOneIn [v₀, v₁, v₂, v₃, v₄] t := by
  have hv₀ : v₀ ∉ [v₁, v₂, v₃, v₄] := (List.nodup_cons.mp hL).1
  have hL₁ := (List.nodup_cons.mp hL).2
  have hv₁ : v₁ ∉ [v₂, v₃, v₄] := (List.nodup_cons.mp hL₁).1
  have hL₂ := (List.nodup_cons.mp hL₁).2
  have hv₂ : v₂ ∉ [v₃, v₄] := (List.nodup_cons.mp hL₂).1
  have hL₃ := (List.nodup_cons.mp hL₂).2
  have hv₃ : v₃ ∉ [v₄] := (List.nodup_cons.mp hL₃).1
  have h03 : v₀ ≠ v₃ := fun h => hv₀ (by simp [h])
  have h14 : v₁ ≠ v₄ := fun h => hv₁ (by simp [h])
  have h04 : v₀ ≠ v₄ := fun h => hv₀ (by simp [h])
  have h23 : v₂ ≠ v₃ := fun h => hv₂ (by simp [h])
  have h13 : v₁ ≠ v₃ := fun h => hv₁ (by simp [h])
  have h24 : v₂ ≠ v₄ := fun h => hv₂ (by simp [h])
  rw [atMostOneIn_cons hv₀, atMostOneIn_cons hv₁, atMostOneIn_cons hv₂, atMostOneIn_cons hv₃]
  simp only [fiveCircuit, Circ.eval, Circ.extend, gateVal_true, gateVal_false, Bool.and_eq_true,
    Bool.or_eq_true, Vpair_triple h03 ht, Vpair_triple h14 ht, Vpair_triple h04 ht,
    Vpair_triple h23 ht, Vpair_triple h13 ht, Vpair_triple h24 ht, noneIn_cons,
    atMostOneIn_singleton]
  have hn : NoneIn ([] : List (Fin n)) t := noneIn_nil t
  by_cases b₀ : v₀ ∈ t <;> by_cases b₁ : v₁ ∈ t <;> by_cases b₂ : v₂ ∈ t <;>
    by_cases b₃ : v₃ ∈ t <;> by_cases b₄ : v₄ ∈ t <;> simp [b₀, b₁, b₂, b₃, b₄, hn]

/-- For `|S| = 5` sp424's circuit is correct on triples and has `5` gates. -/
theorem triple_upper_bound_five (S : Finset (Fin n)) (hS : S.card = 5) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = 5 := by
  have hlen : S.toList.length = 5 := by rw [length_toList, hS]
  obtain ⟨v₀, v₁, v₂, v₃, v₄, hL⟩ :
      ∃ v₀ v₁ v₂ v₃ v₄ : Fin n, S.toList = [v₀, v₁, v₂, v₃, v₄] := by
    rcases h : S.toList with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, _ | ⟨v₅, L⟩⟩⟩⟩⟩⟩ <;>
      rw [h] at hlen <;> simp at hlen
    exact ⟨v₀, v₁, v₂, v₃, v₄, rfl⟩
  have hnd : [v₀, v₁, v₂, v₃, v₄].Nodup := by
    rw [← hL]
    exact nodup_toList S
  refine ⟨fiveCircuit v₀ v₁ v₂ v₃ v₄, fun t ht => ?_, rfl⟩
  rw [fiveCircuit_eval hnd ht, ← hL, atMostOneIn_toList]

/-- **Lb2 at `k = 5`.** For `n ≥ 15` the least size of a monotone circuit over the inputs of
model 2 that is correct on all triples is `5`. -/
theorem triple_size_exact_five (S : Finset (Fin n)) (hS : S.card = 5) (hn : 15 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 5 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_five S hS
  refine ⟨⟨c, hc, hs⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound_k (k := 5) le_rfl (by omega) S hS c' hc'

/-- Lb2 at `k = 5`, gate-list model. -/
theorem triple_size_exact_five_dag (S : Finset (Fin n)) (hS : S.card = 5) (hn : 15 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 5 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_five S hS
  refine ⟨⟨c.toDag, by rw [Circ.toDag_eval]; exact hc, by rw [Circ.toDag_size, hs]⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound_k_dag (k := 5) le_rfl (by omega) S hS c' hc'

/-! ### Lemma H for formulas (PROOF.md Section 7) -/

/-- A monotone formula: a tree of fan-in-2 AND/OR gates whose leaves are variables. -/
inductive Form (α : Type)
  | var (x : α)
  | and (f g : Form α)
  | or (f g : Form α)

namespace Form

variable {α : Type}

/-- The value of the formula at the point `y`. -/
def eval : Form α → (α → Bool) → Bool
  | var x, y => y x
  | and f g, y => f.eval y && g.eval y
  | or f g, y => f.eval y || g.eval y

/-- The number of leaves labelled `y_x`. -/
def leaves [DecidableEq α] (x : α) : Form α → ℕ
  | var q => if q = x then 1 else 0
  | and f g => f.leaves x + g.leaves x
  | or f g => f.leaves x + g.leaves x

/-- The OR gates, each as the pair of its operands. -/
def orGates : Form α → List (Form α × Form α)
  | var _ => []
  | and f g => f.orGates ++ g.orGates
  | or f g => (f, g) :: (f.orGates ++ g.orGates)

/-- The point `x̄`: `0` at `x`, `1` elsewhere. -/
def pt1 [DecidableEq α] (x : α) : α → Bool := fun q => decide (q ≠ x)

/-- The point `x̄z̄`: `0` at `x` and `z`, `1` elsewhere. -/
def pt2 [DecidableEq α] (x z : α) : α → Bool := fun q => decide (q ≠ x ∧ q ≠ z)

/-- The side of `x` at an OR gate with operands `(f, g)` (PROOF.md (H1)): `x ∈ A_g` (`true`)
if `f` is `1` and `g` is `0` at `x̄`, `x ∈ B_g` (`false`) if the reverse. -/
def side [DecidableEq α] (p : Form α × Form α) (x : α) : Option Bool :=
  if p.1.eval (pt1 x) ≠ p.2.eval (pt1 x) then some (p.1.eval (pt1 x)) else none

/-- **PROOF.md (H2).** -/
theorem exists_sep [DecidableEq α] {x z : α} (hxz : x ≠ z) :
    ∀ H : Form α, H.eval (pt1 x) = true → H.eval (pt1 z) = true →
      H.eval (pt2 x z) = false → ∃ p ∈ H.orGates, ∃ b, side p x = some b ∧ side p z = some (!b)
  | var q, h1, h2, h3 => by
    simp only [eval, pt1, pt2, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3
    exact absurd ⟨h1, h2⟩ h3
  | and f g, h1, h2, h3 => by
    simp only [eval, Bool.and_eq_true, Bool.and_eq_false_iff] at h1 h2 h3
    rcases h3 with h3 | h3
    · obtain ⟨p, hp, hs⟩ := exists_sep hxz f h1.1 h2.1 h3
      exact ⟨p, by simp [orGates, hp], hs⟩
    · obtain ⟨p, hp, hs⟩ := exists_sep hxz g h1.2 h2.2 h3
      exact ⟨p, by simp [orGates, hp], hs⟩
  | or f g, h1, h2, h3 => by
    simp only [eval, Bool.or_eq_true, Bool.or_eq_false_iff] at h1 h2 h3
    by_cases hf : f.eval (pt1 x) = true ∧ f.eval (pt1 z) = true
    · obtain ⟨p, hp, hs⟩ := exists_sep hxz f hf.1 hf.2 h3.1
      exact ⟨p, by simp [orGates, hp], hs⟩
    by_cases hg : g.eval (pt1 x) = true ∧ g.eval (pt1 z) = true
    · obtain ⟨p, hp, hs⟩ := exists_sep hxz g hg.1 hg.2 h3.2
      exact ⟨p, by simp [orGates, hp], hs⟩
    refine ⟨(f, g), by simp [orGates], f.eval (pt1 x), ?_⟩
    simp only [side]
    revert h1 h2 hf hg
    generalize f.eval (pt1 x) = a
    generalize g.eval (pt1 x) = b
    generalize f.eval (pt1 z) = c
    generalize g.eval (pt1 z) = d
    cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- **PROOF.md (H4)**: `N_x(H) ≤ m_x(H) - ζ(H)`. -/
theorem count_side_le [DecidableEq α] (x : α) : ∀ H : Form α,
    (H.orGates.countP fun p => (side p x).isSome) +
      (if H.eval (pt1 x) = true then 0 else 1) ≤ H.leaves x
  | var q => by
    by_cases h : q = x <;> simp [orGates, eval, leaves, pt1, h]
  | and f g => by
    have hf := count_side_le x f
    have hg := count_side_le x g
    simp only [orGates, List.countP_append, eval, leaves]
    rcases Bool.eq_false_or_eq_true (f.eval (pt1 x)) with e1 | e1 <;>
    rcases Bool.eq_false_or_eq_true (g.eval (pt1 x)) with e2 | e2 <;>
    simp [e1, e2] at hf hg ⊢ <;> omega
  | or f g => by
    have hf := count_side_le x f
    have hg := count_side_le x g
    have hs : side (f, g) x =
        if f.eval (pt1 x) ≠ g.eval (pt1 x) then some (f.eval (pt1 x)) else none := rfl
    simp only [orGates, List.countP_cons, List.countP_append, eval, leaves]
    rw [hs]
    rcases Bool.eq_false_or_eq_true (f.eval (pt1 x)) with e1 | e1 <;>
    rcases Bool.eq_false_or_eq_true (g.eval (pt1 x)) with e2 | e2 <;>
    simp [e1, e2] at hf hg ⊢ <;> omega

/-- **Lemma H (PROOF.md Section 7; Hansel 1964, Krichevskii 1964).** Let `Φ` be a monotone
formula with leaf counts `m_x`. If `Φ(x̄) = 1` for every `x ∈ U` and `Φ(x̄z̄) = 0` for all
distinct `x, z ∈ U`, then `∑_{x ∈ U} 2^(-m_x) ≤ 1`. (Leaves `y_q` with `q ∉ U` are allowed; they
are `1` at these points.) -/
theorem lemma_H [DecidableEq α] (U : Finset α) (Φ : Form α)
    (h1 : ∀ x ∈ U, Φ.eval (pt1 x) = true)
    (h0 : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → Φ.eval (pt2 x z) = false) :
    ∑ x ∈ U, (2⁻¹ : ℚ) ^ Φ.leaves x ≤ 1 := by
  have hK := kraft_list (Φ.orGates.map side) U (by
    intro x hx z hz hxz
    obtain ⟨p, hp, b, hb1, hb2⟩ := exists_sep hxz Φ (h1 x hx) (h1 z hz) (h0 x hx z hz hxz)
    exact ⟨side p, List.mem_map.mpr ⟨p, hp, rfl⟩, b, hb1, hb2⟩)
  refine le_trans (sum_le_sum fun x _ => ?_) hK
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_14
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have h := count_side_le x Φ
  rw [List.countP_map]
  have e : Φ.orGates.countP ((fun φ : α → Option Bool => (φ x).isSome) ∘ side) =
      Φ.orGates.countP fun p => (side p x).isSome := rfl
  rw [e]
  omega

end Form

end GlueSlices

#print axioms GlueSlices.correctFn_iff
#print axioms GlueSlices.pair_lower_bound
#print axioms GlueSlices.pair_lower_bound'
#print axioms GlueSlices.pair_lower_bound_dag
#print axioms GlueSlices.pair_upper_bound
#print axioms GlueSlices.pair_upper_bound_dag
#print axioms GlueSlices.pair_size_exact
#print axioms GlueSlices.pair_size_exact_dag
#print axioms GlueSlices.triple_lower_bound
#print axioms GlueSlices.triple_lower_bound'
#print axioms GlueSlices.triple_lower_bound_dag
#print axioms GlueSlices.triple_upper_bound
#print axioms GlueSlices.triple_upper_bound_three_mul
#print axioms GlueSlices.glue_excess
#print axioms GlueSlices.glue_excess_exists
#print axioms GlueSlices.glue_size_exact
#print axioms GlueSlices.glue_size_exact_dag
#print axioms GlueSlices.Circ.toDag_size
#print axioms GlueSlices.Circ.toDag_eval
#print axioms GlueSlices.triple_upper_bound_dag
#print axioms GlueSlices.triple_size_bounds
#print axioms GlueSlices.triple_size_bounds_dag
#print axioms GlueSlices.glue_excess_dag
#print axioms GlueSlices.glue_excess_arith
#print axioms GlueSlices.triple_upper_bound_pairstep
#print axioms GlueSlices.triple_upper_bound_pairstep_exact
#print axioms GlueSlices.triple_upper_bound_pairstep_dag
#print axioms GlueSlices.triple_upper_bound_pairstep_exact_dag
#print axioms GlueSlices.triple_lower_bound_dag'
#print axioms GlueSlices.triple_size_bounds'
#print axioms GlueSlices.triple_size_bounds_parity
#print axioms GlueSlices.triple_size_bounds_dag'
#print axioms GlueSlices.triple_size_exact_three
#print axioms GlueSlices.triple_size_exact_four
#print axioms GlueSlices.triple_size_exact_three_dag
#print axioms GlueSlices.triple_size_exact_four_dag
#print axioms GlueSlices.kraft_list
#print axioms GlueSlices.kraft
#print axioms GlueSlices.Form.lemma_H
#print axioms GlueSlices.exists_fresh_pair
#print axioms GlueSlices.cover_tight
#print axioms GlueSlices.Dag.card_side_le
#print axioms GlueSlices.triple_structure_dag
#print axioms GlueSlices.triple_structure_four
#print axioms GlueSlices.triple_lower_bound_k_dag
#print axioms GlueSlices.triple_lower_bound_k
#print axioms GlueSlices.triple_size_bounds_k
#print axioms GlueSlices.triple_size_bounds_k_dag
#print axioms GlueSlices.triple_upper_bound_five
#print axioms GlueSlices.triple_size_exact_five
#print axioms GlueSlices.triple_size_exact_five_dag

/-! ## sp446: Lb2(k) ≥ k + 1 for k ≥ 6 (sp431 PROOF.md Theorem 3)

The proof of PROOF.md Section 10, run on the gate list. Instead of the expansion `Φ` and
Lemma H' (constant leaves), Hansel's count is taken on the test triples `{x, w, w'}` of a vertex
set `V ⊆ S` with only the *live* OR gates as splitters (both operands `1` at some test triple
of `V`, `Dag.sideL`): a wire that is constant on `V` never splits, which is Lemma H' for the
gate list. The slot count `Dag.card_sideL_le` (Lemma K (K2) with fan-out multiplicities) bounds
the live splitters at `x` by the live read inputs that are `0` at `x`, plus the fan-out excess
of the live wires that are `0` at `x`, minus the gates that are constant `0` on `V` and read a
live wire that is `0` at `x`. The cases of PROOF.md:
* an input `x_j` is read (α2 with `x_v`): then it is the only one, the circuit is read-once and
  `c_x ≤ 2` on `V = S - {j}`, so `(k - 1) / 4 ≤ 1`;
* no `x_j` is read (α1, α2 with `R_vl`, α3, β, γ): `∑_{x ∈ S} c_x ≤ 2|D| + 2 · (fan-out excess)
  ≤ 2k + 2`, so `(k - 1) / 4 ≤ 1`. For γ this needs PROOF.md's claim `|Z*| ≤ 2` for a gate `G`
  of fan-out two; it is proved by Hansel's count on `V = Z*`, where `G` is dead and a descent
  from `G` finds a slot that a live `0`-wire fills in a dead gate (`Dag.exists_dead_slot`). -/

namespace GlueSlices

open Finset

variable {n : ℕ}

deriving instance DecidableEq for Inp

private theorem wm__gh_jkivilin_7a0f616c_14 : True := trivial

theorem bool_true_of_ne {a b : Bool} (h : a ≠ b) (ha : a = false) : b = true := by
  subst ha
  cases b <;> simp_all

namespace Dag

variable {ι : Type}

/-- The number of operand slots of the gates of `U` filled by the wire `w`. -/
def fanout [DecidableEq ι] (c : Dag ι) (U : Finset ℕ) (w : ι ⊕ ℕ) : ℕ :=
  ((U ×ˢ (univ : Finset Bool)).filter fun p => c.opnd p.1 p.2 = w).card

/-- A wire is live on the points `pt y`, `y ∈ V`, if it is `1` at one of them. -/
def Live {α : Type} (c : Dag ι) (pt : α → ι → Bool) (V : Finset α) (w : ι ⊕ ℕ) : Bool :=
  decide (∃ y ∈ V, c.wireValue (pt y) w = true)

theorem live_iff {α : Type} (c : Dag ι) (pt : α → ι → Bool) (V : Finset α) (w : ι ⊕ ℕ) :
    c.Live pt V w = true ↔ ∃ y ∈ V, c.wireValue (pt y) w = true := by
  simp [Live]

theorem live_eq_false_iff {α : Type} (c : Dag ι) (pt : α → ι → Bool) (V : Finset α)
    (w : ι ⊕ ℕ) : c.Live pt V w = false ↔ ∀ y ∈ V, c.wireValue (pt y) w = false := by
  rw [← Bool.not_eq_true, live_iff]
  simp only [not_exists, not_and, Bool.not_eq_true]

/-- The side of gate `g` for Hansel's count on the points `pt y`, `y ∈ V`: the side of
`Dag.side` if both operands are live, `none` otherwise. -/
def sideL {α : Type} (c : Dag ι) (pt : α → ι → Bool) (V : Finset α) (inp : ι → Bool) (g : ℕ) :
    Option Bool :=
  if c.Live pt V (c.opnd g true) && c.Live pt V (c.opnd g false) then c.side inp g else none

/-- A gate that puts two points of `V` on opposite sides has live operands. -/
theorem sideL_of_side {α : Type} (c : Dag ι) (pt : α → ι → Bool) (V : Finset α) {x z : α}
    (hx : x ∈ V) (hz : z ∈ V) {g : ℕ} {b : Bool}
    (h1 : c.side (pt x) g = some b) (h2 : c.side (pt z) g = some (!b)) :
    c.sideL pt V (pt x) g = some b ∧ c.sideL pt V (pt z) g = some (!b) := by
  have hl : c.Live pt V (c.opnd g true) = true ∧ c.Live pt V (c.opnd g false) = true := by
    simp only [side] at h1 h2
    by_cases e1 : c.gAnd g = false ∧
        c.wireValue (pt x) (c.opnd g true) ≠ c.wireValue (pt x) (c.opnd g false)
    · rw [ite_eq_left e1, Option.some.injEq] at h1
      by_cases e2 : c.gAnd g = false ∧
          c.wireValue (pt z) (c.opnd g true) ≠ c.wireValue (pt z) (c.opnd g false)
      · rw [ite_eq_left e2, Option.some.injEq] at h2
        rw [live_iff, live_iff]
        cases b
        · exact ⟨⟨z, hz, by simpa using h2⟩, ⟨x, hx, bool_true_of_ne e1.2 h1⟩⟩
        · exact ⟨⟨x, hx, h1⟩, ⟨z, hz, bool_true_of_ne e2.2 (by simpa using h2)⟩⟩
      · rw [ite_eq_right e2] at h2
        exact absurd h2 (by simp)
    · rw [ite_eq_right e1] at h1
      exact absurd h1 (by simp)
  simp [sideL, hl.1, hl.2, h1, h2]

/-- A live gate: both operands of a live AND gate are live, one of a live OR gate is. -/
theorem live_gate {α : Type} (c : Dag ι) (pt : α → ι → Bool) (V : Finset α) {g : ℕ}
    (hg : g < c.size) :
    c.Live pt V (.inr g) = true →
      (c.gAnd g = true →
        c.Live pt V (c.opnd g true) = true ∧ c.Live pt V (c.opnd g false) = true) ∧
      (c.gAnd g = false →
        c.Live pt V (c.opnd g true) = true ∨ c.Live pt V (c.opnd g false) = true) := by
  intro h
  rw [live_iff] at h
  obtain ⟨y, hy, h1⟩ := h
  rw [c.wireValue_inr _ hg] at h1
  simp only [live_iff]
  constructor
  · intro ha
    simp only [ha, gateVal_true, Bool.and_eq_true] at h1
    exact ⟨⟨y, hy, h1.1⟩, ⟨y, hy, h1.2⟩⟩
  · intro ha
    simp only [ha, gateVal_false, Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact Or.inl ⟨y, hy, h1⟩
    · exact Or.inr ⟨y, hy, h1⟩

/-- **The slot count** (PROOF.md Lemma K (K2), with fan-out multiplicities and live wires).
Under `inp`, the live splitters of `U` plus the dead gates of `U` (constant `0` on `V`) that
read a live wire that is `0` are at most the live read inputs that are `0`, plus the fan-out
excess `fanout - 1` of the live wires of `D ∪ U` that are `0`. -/
theorem card_sideL_le [DecidableEq ι] {α : Type} (c : Dag ι) {D : Finset ι} {U : Finset ℕ}
    (hU : ∀ g ∈ U, g < c.size) (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U)
    (pt : α → ι → Bool) (V : Finset α) (inp : ι → Bool) :
    (U.filter fun g => (c.sideL pt V inp g).isSome).card +
      (U.filter fun g => c.wireValue inp (.inr g) = false ∧ c.Live pt V (.inr g) = false ∧
        ∃ b, c.wireValue inp (c.opnd g b) = false ∧ c.Live pt V (c.opnd g b) = true).card ≤
    (D.filter fun a => inp a = false ∧ c.Live pt V (.inl a) = true).card +
      ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue inp q = false ∧ c.Live pt V q = true),
        (c.fanout U q - 1) := by
  -- the slots filled by a live wire that is `0`, counted gate by gate
  have hB : (U.filter fun g => (c.sideL pt V inp g).isSome).card +
      (U.filter fun g => c.wireValue inp (.inr g) = false ∧ c.Live pt V (.inr g) = true).card +
      (U.filter fun g => c.wireValue inp (.inr g) = false ∧ c.Live pt V (.inr g) = false ∧
        ∃ b, c.wireValue inp (c.opnd g b) = false ∧ c.Live pt V (c.opnd g b) = true).card ≤
      ((U ×ˢ (univ : Finset Bool)).filter fun p =>
        c.wireValue inp (c.opnd p.1 p.2) = false ∧ c.Live pt V (c.opnd p.1 p.2) = true).card := by
    rw [card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib,
      ← sum_add_distrib, sum_product]
    apply sum_le_sum
    intro g hg
    rw [Fintype.sum_bool]
    dsimp only
    have hlg := c.live_gate pt V (hU g hg)
    have hv := c.wireValue_inr inp (hU g hg)
    simp only [sideL, side, Bool.exists_bool, hv]
    rcases Bool.eq_false_or_eq_true (c.gAnd g) with e0 | e0 <;>
    rcases Bool.eq_false_or_eq_true (c.wireValue inp (c.opnd g true)) with e1 | e1 <;>
    rcases Bool.eq_false_or_eq_true (c.wireValue inp (c.opnd g false)) with e2 | e2 <;>
    rcases Bool.eq_false_or_eq_true (c.Live pt V (c.opnd g true)) with e3 | e3 <;>
    rcases Bool.eq_false_or_eq_true (c.Live pt V (c.opnd g false)) with e4 | e4 <;>
    rcases Bool.eq_false_or_eq_true (c.Live pt V (.inr g)) with e5 | e5 <;>
    simp [e0, e1, e2, e3, e4, e5, Circ.gateVal] at hlg ⊢
  -- the same slots, counted wire by wire
  have H : Set.MapsTo (fun p : ℕ × Bool => c.opnd p.1 p.2)
      ↑((U ×ˢ (univ : Finset Bool)).filter fun p =>
        c.wireValue inp (c.opnd p.1 p.2) = false ∧ c.Live pt V (c.opnd p.1 p.2) = true)
      ↑((D.disjSum U).filter (fun q => c.wireValue inp q = false ∧ c.Live pt V q = true)) := by
    intro p hp
    rw [mem_coe, mem_filter] at hp
    rw [mem_coe, mem_filter]
    exact ⟨hcl p.1 (mem_product.mp hp.1).1 p.2, hp.2⟩
  have hA : ((U ×ˢ (univ : Finset Bool)).filter fun p =>
        c.wireValue inp (c.opnd p.1 p.2) = false ∧ c.Live pt V (c.opnd p.1 p.2) = true).card =
      ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue inp q = false ∧ c.Live pt V q = true),
        c.fanout U q := by
    rw [card_eq_sum_card_fiberwise H]
    apply sum_congr rfl
    intro q hq
    rw [filter_filter]
    unfold Dag.fanout
    congr 1
    apply filter_congr
    intro p _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have h' : c.opnd p.1 p.2 = q := h
      rw [h']
      exact (mem_filter.mp hq).2
  have hC : ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue inp q = false ∧ c.Live pt V q = true),
        c.fanout U q ≤
      ((D.disjSum U).filter (fun q => c.wireValue inp q = false ∧ c.Live pt V q = true)).card +
      ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue inp q = false ∧ c.Live pt V q = true),
        (c.fanout U q - 1) := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum fun q _ => by omega
  have hD : ((D.disjSum U).filter
        (fun q => c.wireValue inp q = false ∧ c.Live pt V q = true)).card =
      (D.filter fun a => inp a = false ∧ c.Live pt V (.inl a) = true).card +
      (U.filter fun g => c.wireValue inp (.inr g) = false ∧ c.Live pt V (.inr g) = true).card := by
    rw [card_filter_disjSum]
    rfl
  omega

/-- **The descent of the claim in PROOF.md (γ).** If every read input that is `0` under `inp`
is live, then below a dead gate (constant `0` on `V`) that is `0` under `inp` some dead gate
reads a live wire that is `0` under `inp`. -/
theorem exists_dead_slot {α : Type} (c : Dag ι) {D : Finset ι} {U : Finset ℕ}
    (hU : ∀ g ∈ U, g < c.size) (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_15
    (pt : α → ι → Bool) (V : Finset α) (inp : ι → Bool)
    (hD : ∀ a ∈ D, inp a = false → c.Live pt V (.inl a) = true) :
    ∀ g ∈ U, c.wireValue inp (.inr g) = false → c.Live pt V (.inr g) = false →
      ∃ g' ∈ U, c.wireValue inp (.inr g') = false ∧ c.Live pt V (.inr g') = false ∧
        ∃ b, c.wireValue inp (c.opnd g' b) = false ∧ c.Live pt V (c.opnd g' b) = true := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg h0 hl
    have hz : ∃ b, c.wireValue inp (c.opnd g b) = false := by
      rw [c.wireValue_inr inp (hU g hg)] at h0
      cases hga : c.gAnd g
      · simp only [hga, gateVal_false, Bool.or_eq_false_iff] at h0
        exact ⟨true, h0.1⟩
      · simp only [hga, gateVal_true, Bool.and_eq_false_iff] at h0
        rcases h0 with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
    obtain ⟨b, hb⟩ := hz
    cases hlb : c.Live pt V (c.opnd g b)
    · rcases mem_disjSum.mp (hcl g hg b) with ⟨a, ha, he⟩ | ⟨j, hj, he⟩
      · rw [← he] at hb hlb
        have := hD a ha hb
        rw [hlb] at this
        exact absurd this Bool.false_ne_true
      · rw [← he] at hb hlb
        exact ih j (c.opnd_lt (hU g hg) b he.symm) hj hb hlb
    · exact ⟨g, hg, h0, hl, b, hb, hlb⟩

/-- **PROOF.md (T1)**, the slot identity: the fan-out excess of the used wires and the read
inputs together are at most `|U| + 1`. -/
theorem sum_fanout_le [DecidableEq ι] (c : Dag ι) {D : Finset ι} {U : Finset ℕ}
    (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U)
    (hmin : ∀ w ∈ D.disjSum U, w = lift c.out ∨ ∃ g ∈ U, ∃ b, w = c.opnd g b) :
    (∑ q ∈ D.disjSum U, (c.fanout U q - 1)) + D.card ≤ U.card + 1 := by
  have H : Set.MapsTo (fun p : ℕ × Bool => c.opnd p.1 p.2) ↑(U ×ˢ (univ : Finset Bool))
      ↑(D.disjSum U) := by
    intro p hp
    rw [mem_coe] at hp ⊢
    exact hcl p.1 (mem_product.mp hp).1 p.2
  have h1 : (U ×ˢ (univ : Finset Bool)).card = ∑ q ∈ D.disjSum U, c.fanout U q :=
    card_eq_sum_card_fiberwise H
  rw [card_product, card_univ, Fintype.card_bool] at h1
  have h2 : ∀ q ∈ D.disjSum U,
      (c.fanout U q - 1) + 1 ≤ c.fanout U q + (if q = lift c.out then 1 else 0) := by
    intro q hq
    rcases hmin q hq with h | ⟨g, hg, b, rfl⟩
    · rw [ite_eq_left h]
      omega
    · have : 1 ≤ c.fanout U (c.opnd g b) :=
        card_pos.mpr ⟨(g, b), mem_filter.mpr ⟨mem_product.mpr ⟨hg, mem_univ _⟩, rfl⟩⟩
      split_ifs <;> omega
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_disjSum, smul_eq_mul, mul_one] at h3
  have h4 : ∑ q ∈ D.disjSum U, (if q = lift c.out then 1 else 0) ≤ 1 := by
    rw [← card_filter]
    apply card_le_one.mpr
    intro a ha b hb
    rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
  omega

end Dag

/-! ### Inputs on the test triples of a vertex set -/

/-- Whether an input is an `x_j`. -/
def Inp.isX : Inp n → Bool
  | .x _ => true
  | _ => false

private theorem wm__gh_jkivilin_7a0f616c_15 : True := trivial

theorem Inp.isX_eq_true {a : Inp n} (h : a.isX = true) : ∃ j, a = .x j := by
  cases a <;> simp_all [Inp.isX]

theorem Inp.ne_x_of_isX {a : Inp n} (h : a.isX = false) : ∀ j, a ≠ .x j := by
  rintro j rfl
  simp [Inp.isX] at h

/-- The assignment of the inputs on the triple `{y, w, w'}`. -/
def tpt (w w' : Fin n) (y : Fin n) : Inp n → Bool := fun a => a.val {y, w, w'}

/-- The family of Hansel's count on the test triples of `V`: the inputs (`Inp.side`) and the
live gates (`Dag.sideL`). -/
def famSideL (S : Finset (Fin n)) (c : Dag (Inp n)) (w w' : Fin n) (V : Finset (Fin n)) :
    Inp n ⊕ ℕ → Fin n → Option Bool
  | .inl a, x => a.side S x
  | .inr g, x => c.sideL (tpt w w') V (tpt w w' x) g

/-- **PROOF.md (H2), (H3) and (K1) on a vertex set `V ⊆ S`** (Lemma H' for the gate list):
Hansel's count with the live gates as splitters. -/
theorem kraft_live (S : Finset (Fin n)) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval)
    {D : Finset (Inp n)} {U : Finset ℕ} (hU : ∀ g ∈ U, g < c.size)
    (hout : Dag.lift c.out ∈ D.disjSum U) (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U)
    {w w' : Fin n} (hww : w ≠ w') (hw : w ∉ S) (hw' : w' ∉ S)
    (hwD : ∀ a ∈ D, w ∉ a.verts ∧ w' ∉ a.verts) (V : Finset (Fin n)) (hV : V ⊆ S) :
    ∑ x ∈ V, (2⁻¹ : ℚ) ^ ((D.disjSum U).filter
      fun i => (famSideL S c w w' V i x).isSome).card ≤ 1 := by
  have hneS : ∀ x ∈ S, x ≠ w ∧ x ≠ w' :=
    fun x hx => ⟨fun h => hw (h ▸ hx), fun h => hw' (h ▸ hx)⟩
  have hgood : ∀ x ∈ S, c.eval (fun a => a.val {x, w, w'}) = true := by
    intro x hx
    rw [hc _ (card_eq_three.mpr ⟨x, w, w', (hneS x hx).1, (hneS x hx).2, hww, rfl⟩)]
    have hsub : ({x, w, w'} : Finset (Fin n)) ∩ S ⊆ {x} := by
      intro v hv
      simp only [mem_inter, mem_insert, mem_singleton] at hv ⊢
      rcases hv with ⟨rfl | rfl | rfl, hv⟩
      · rfl
      · exact absurd hv hw
      · exact absurd hv hw'
    simpa using card_le_card hsub
  refine kraft (D.disjSum U) (famSideL S c w w' V) V ?_
  intro x hx z hz hxz
  have hxS := hV hx
  have hzS := hV hz
  have h3 : c.eval (fun a => a.val {x, z, w}) = false := by
    rw [← Bool.not_eq_true,
      hc _ (card_eq_three.mpr ⟨x, z, w, hxz, (hneS x hxS).1, (hneS z hzS).1, rfl⟩)]
    have hsub : ({x, z} : Finset (Fin n)) ⊆ {x, z, w} ∩ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      simp only [mem_inter, mem_insert, mem_singleton]
      rcases hv with rfl | rfl
      · exact ⟨Or.inl rfl, hxS⟩
      · exact ⟨Or.inr (Or.inl rfl), hzS⟩
    have h := card_le_card hsub
    rw [card_pair hxz] at h
    omega
  rcases c.walk hU hcl (fun a => a.val {x, w, w'}) (fun a => a.val {z, w, w'})
      (fun a => a.val {x, z, w}) (fun a => ∃ b, a.side S x = some b ∧ a.side S z = some (!b))
      (fun a ha e1 e2 e3 =>
        Inp.side_sep hxS hzS hxz hw hw' hww (hwD a ha).1 (hwD a ha).2 e1 e2 e3)
      _ hout (hgood x hxS) (hgood z hzS) h3 with ⟨a, ha, b, hb1, hb2⟩ | ⟨g, hg, b, hb1, hb2⟩
  · exact ⟨.inl a, inl_mem_disjSum.mpr ha, b, hb1, hb2⟩
  · obtain ⟨e1, e2⟩ := c.sideL_of_side (tpt w w') V hx hz hb1 hb2
    exact ⟨.inr g, inr_mem_disjSum.mpr hg, b, e1, e2⟩

/-- **PROOF.md (T3.1)/(K3) at one vertex**: for `x ∈ V ⊆ S`, if no read `x_j` is live on `V`,
the number `c_x` of splitters at `x` plus the dead gates reading a live `0`-wire is at most
`|D_x|` plus the fan-out excess of the live wires that are `0` at `x`. -/
theorem cx_le (S : Finset (Fin n)) (c : Dag (Inp n)) {D : Finset (Inp n)} {U : Finset ℕ}
    (hU : ∀ g ∈ U, g < c.size) (hcl : ∀ g ∈ U, ∀ b, c.opnd g b ∈ D.disjSum U)
    {w w' : Fin n} (hww : w ≠ w') (hw : w ∉ S) (hw' : w' ∉ S)
    (hwD : ∀ a ∈ D, w ∉ a.verts ∧ w' ∉ a.verts) (V : Finset (Fin n)) (hV : V ⊆ S)
    (hxV : ∀ j, Inp.x j ∈ D → j ∉ V) {x : Fin n} (hx : x ∈ V) :
    ((D.disjSum U).filter fun i => (famSideL S c w w' V i x).isSome).card +
      (U.filter fun g => c.wireValue (tpt w w' x) (.inr g) = false ∧
        c.Live (tpt w w') V (.inr g) = false ∧
        ∃ b, c.wireValue (tpt w w' x) (c.opnd g b) = false ∧
          c.Live (tpt w w') V (c.opnd g b) = true).card ≤
    (D.filter fun a => x ∈ a.verts).card +
      ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue (tpt w w' x) q = false ∧
        c.Live (tpt w w') V q = true), (c.fanout U q - 1) := by
  have hxS := hV hx
  have hxw : x ≠ w := fun h => hw (h ▸ hxS)
  have hxw' : x ≠ w' := fun h => hw' (h ▸ hxS)
  have hslot : (U.filter fun g => (c.sideL (tpt w w') V (tpt w w' x) g).isSome).card +
      (U.filter fun g => c.wireValue (tpt w w' x) (.inr g) = false ∧
        c.Live (tpt w w') V (.inr g) = false ∧
        ∃ b, c.wireValue (tpt w w' x) (c.opnd g b) = false ∧
          c.Live (tpt w w') V (c.opnd g b) = true).card ≤
      (D.filter fun a => tpt w w' x a = false ∧ c.Live (tpt w w') V (.inl a) = true).card +
      ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue (tpt w w' x) q = false ∧
        c.Live (tpt w w') V q = true), (c.fanout U q - 1) :=
    c.card_sideL_le hU hcl (tpt w w') V (tpt w w' x)
  have e : ((D.disjSum U).filter fun i => (famSideL S c w w' V i x).isSome).card =
      (D.filter fun a => (a.side S x).isSome).card +
        (U.filter fun g => (c.sideL (tpt w w') V (tpt w w' x) g).isSome).card :=
    card_filter_disjSum _ _ _
  have hsub : (D.filter fun a => (a.side S x).isSome) ∪
      (D.filter fun a => tpt w w' x a = false ∧ c.Live (tpt w w') V (.inl a) = true) ⊆
      D.filter fun a => x ∈ a.verts := by
    intro a ha
    simp only [mem_union, mem_filter] at ha ⊢
    rcases ha with ⟨ha, h⟩ | ⟨ha, h0, hl⟩
    · exact ⟨ha, Inp.mem_verts_of_side h⟩
    · refine ⟨ha, Inp.mem_verts_of_val_false ?_ hxw hxw' hww (hwD a ha).1 (hwD a ha).2 h0⟩
      rintro j rfl
      rw [Dag.live_iff] at hl
      obtain ⟨y, hy, hy1⟩ := hl
      have hj : (Inp.x j : Inp n).val {y, w, w'} = true := hy1
      simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at hj
      have hwj := hwD _ ha
      simp only [Inp.verts, mem_singleton] at hwj
      rcases hj with rfl | rfl | rfl
      · exact hxV _ ha hy
      · exact hwj.1 rfl
      · exact hwj.2 rfl
  have hdisj : Disjoint (D.filter fun a => (a.side S x).isSome)
      (D.filter fun a => tpt w w' x a = false ∧ c.Live (tpt w w') V (.inl a) = true) := by
    rw [disjoint_filter]
    intro a ha e1 e2
    have h1 := Inp.val_of_side hxw hxw' hww (hwD a ha).1 (hwD a ha).2 e1
    have h2 : a.val {x, w, w'} = false := e2.1
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hun := card_union_of_disjoint hdisj
  have hle := card_le_card hsub
  omega

/-- `2^(-m) ≥ (4 - m) / 8` (the chord of `2^(-m)` through `m = 2, 3`). -/
theorem pow_half_ge (m : ℕ) : (4 - (m : ℚ)) / 8 ≤ (2⁻¹ : ℚ) ^ m := by
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> norm_num
  · have h1 : (4 : ℚ) ≤ m := by exact_mod_cast h
    have h2 : (0 : ℚ) < (2⁻¹ : ℚ) ^ m := by positivity
    linarith

theorem sum_pow_half_ge {α : Type} (V : Finset α) (f : α → ℕ) :
    (4 * (V.card : ℚ) - ∑ x ∈ V, (f x : ℚ)) / 8 ≤ ∑ x ∈ V, (2⁻¹ : ℚ) ^ f x := by
  have h := sum_le_sum fun x (_ : x ∈ V) => pow_half_ge (f x)
  have e : ∑ x ∈ V, (4 - (f x : ℚ)) / 8 = (4 * (V.card : ℚ) - ∑ x ∈ V, (f x : ℚ)) / 8 := by
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **PROOF.md (T2)**: Step 1 with `|D| ≤ k + 1` and `k ≥ 6`. -/
theorem exists_fresh_pair_k1 {k : ℕ} (hk : 6 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (F : (Inp n → Bool) → Bool) (hc : TripleCorrectFn S F)
    (D : Finset (Inp n)) (hD : D.card ≤ k + 1)
    (hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true) :
    ∃ w w' : Fin n, w ≠ w' ∧ w ∉ S ∧ w' ∉ S ∧ ∀ a ∈ D, w ∉ a.verts ∧ w' ∉ a.verts := by
  classical
  have hMcard : (D.biUnion Inp.verts).card ≤ D.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun a _ => a.card_verts_le)
  have hM : ∀ a ∈ D, ∀ v ∈ a.verts, v ∈ D.biUnion Inp.verts :=
    fun a ha v hv => mem_biUnion.mpr ⟨a, ha, hv⟩
  by_cases h2 : 4 ≤ (S ∩ D.biUnion Inp.verts).card
  · -- at least four vertices of `S` are mentioned: count
    have h1 := card_union_add_card_inter S (D.biUnion Inp.verts)
    have hcompl : 1 < ((S ∪ D.biUnion Inp.verts)ᶜ).card := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.mp hcompl
    simp only [mem_compl, mem_union, not_or] at hw hw'
    exact ⟨w, w', hww, hw.1, hw'.1, fun a ha =>
      ⟨fun h => hw.2 (hM a ha w h), fun h => hw'.2 (hM a ha w' h)⟩⟩
  · -- at most three are: the good triple `{p₁, y, z}` against the bad triple `{p₁, p₂, p₃}`
    exfalso
    push Not at h2
    have h3 : 2 < (S \ D.biUnion Inp.verts).card := by
      have := card_sdiff_add_card_inter S (D.biUnion Inp.verts)
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := two_lt_card.mp h3
    rw [mem_sdiff] at hp₁ hp₂ hp₃
    have hX : (univ.filter fun j : Fin n => Inp.x j ∈ D).card ≤ D.card := by
      have hsub : (univ.filter fun j : Fin n => Inp.x j ∈ D).image Inp.x ⊆ D := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hj).2
      have hinj := card_image_of_injective (univ.filter fun j : Fin n => Inp.x j ∈ D)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_16
        (fun i j (h : Inp.x i = Inp.x j) => Inp.x.inj h)
      have := card_le_card hsub
      omega
    have hcompl : 1 < ((S ∪ univ.filter fun j : Fin n => Inp.x j ∈ D)ᶜ).card := by
      have := card_union_le S (univ.filter fun j : Fin n => Inp.x j ∈ D)
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hcompl
    simp only [mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hy hz
    have hp₁y : p₁ ≠ y := fun h => hy.1 (h ▸ hp₁.1)
    have hp₁z : p₁ ≠ z := fun h => hz.1 (h ▸ hp₁.1)
    have hc3 : ({p₁, p₂, p₃} : Finset (Fin n)).card = 3 :=
      card_eq_three.mpr ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
    have hg : F (fun a => a.val {p₁, y, z}) = true := by
      rw [hc _ (card_eq_three.mpr ⟨p₁, y, z, hp₁y, hp₁z, hyz, rfl⟩)]
      have hsub : ({p₁, y, z} : Finset (Fin n)) ∩ S ⊆ {p₁} := by
        intro v hv
        simp only [mem_inter, mem_insert, mem_singleton] at hv ⊢
        rcases hv with ⟨rfl | rfl | rfl, hv⟩
        · rfl
        · exact absurd hv hy.1
        · exact absurd hv hz.1
      simpa using card_le_card hsub
    have hb : F (fun a => a.val {p₁, p₂, p₃}) = false := by
      rw [← Bool.not_eq_true, hc _ hc3]
      have hsub : ({p₁, p₂, p₃} : Finset (Fin n)) ⊆ S := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp₁.1
        · exact hp₂.1
        · exact hp₃.1
      rw [inter_eq_left.mpr hsub, hc3]
      omega
    obtain ⟨a, ha, hag, hab⟩ := exists_separating_input hmono hg hb
    by_cases hax : ∃ j, a = .x j
    · obtain ⟨j, rfl⟩ := hax
      simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at hag
      rcases hag with e | e | e
      · exact hp₁.2 (hM _ ha _ (by simp [Inp.verts, e]))
      · exact hy.2 (e ▸ ha)
      · exact hz.2 (e ▸ ha)
    · push Not at hax
      have hd : Disjoint ({p₁, p₂, p₃} : Finset (Fin n)) a.verts := by
        rw [disjoint_left]
        intro v hv hva
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp₁.2 (hM a ha _ hva)
        · exact hp₂.2 (hM a ha _ hva)
        · exact hp₃.2 (hM a ha _ hva)
      rw [Inp.val_of_disjoint a hax hc3 hd] at hab
      exact Bool.noConfusion hab

/-! ### Theorem 3 -/

/-- **sp431 Theorem 3 (PROOF.md Section 10), gate-list model.** For `k ≥ 6` and `n ≥ 3k`, a
monotone circuit over the inputs of model 2 that is correct on all triples has at least
`k + 1` gates. -/
theorem triple_lower_bound_k1_dag {k : ℕ} (hk : 6 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) : k + 1 ≤ c.size := by
  classical
  by_contra hlt
  push Not at hlt
  -- (T1): the used part, `|D| + fan-out excess ≤ |U| + 1 ≤ k + 1`
  obtain ⟨D, U, hU, hout, hcl, hmin⟩ := c.exists_used
  have hUs : U.card ≤ c.size := by
    have h := card_le_card (show U ⊆ range c.size from fun g hg => mem_range.mpr (hU g hg))
    rwa [card_range] at h
  have hDU := c.card_used_le hmin
  have hexc := c.sum_fanout_le hcl hmin
  have hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      c.eval inp = true → c.eval inp' = true :=
    fun inp inp' h => c.used_mono hU hcl inp inp' h _ hout
  -- (T2): two fresh vertices
  obtain ⟨w, w', hww, hw, hw', hwD⟩ :=
    exists_fresh_pair_k1 hk hn S hS c.eval hc D (by omega) hmono
  have hneS : ∀ x ∈ S, x ≠ w ∧ x ≠ w' :=
    fun x hx => ⟨fun h => hw (h ▸ hx), fun h => hw' (h ▸ hx)⟩
  -- (T3): servers, which are never `x_j`; the weight count on the other inputs `D'`
  have hsrv : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D, v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false :=
    fun i hi v hv hiv => exists_server hc hmono hww hw hw' hwD hi hv hiv
  obtain ⟨D', hD'⟩ : ∃ D', D' = D.filter fun a => a.isX = false := ⟨_, rfl⟩
  have hmemD' : ∀ a ∈ D, a.isX = false → a ∈ D' := fun a ha h => by
    rw [hD']
    exact mem_filter.mpr ⟨ha, h⟩
  have hsrv' : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D', v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false := by
    intro i hi v hv hiv
    obtain ⟨a, ha, hva, h1, h2⟩ := hsrv i hi v hv hiv
    refine ⟨a, hmemD' a ha ?_, hva, h1, h2⟩
    cases hax : a.isX
    · rfl
    · exfalso
      obtain ⟨j, rfl⟩ := Inp.isX_eq_true hax
      simp only [Inp.verts, mem_singleton] at hva
      subst hva
      simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at h1
      rcases h1 with e | e | e
      · exact hiv e.symm
      · exact hw (e ▸ hv)
      · exact hw' (e ▸ hv)
  have hD'D : D' ⊆ D := by
    rw [hD']
    exact filter_subset _ _
  have hwD' : ∀ a ∈ D', w ∉ a.verts ∧ w' ∉ a.verts := fun a ha => hwD a (hD'D ha)
  have hcov' := triple_cover (by omega) S hS D' hww hw hw' hwD' hsrv'
  have hkD' : S.card ≤ D'.card := card_le_of_cover S D' Inp.verts Inp.card_verts_le hcov'
  have hD'c : D'.card ≤ D.card := card_le_card hD'D
  by_cases hX : ∃ j, Inp.x j ∈ D
  · -- PROOF.md (α2) with `x_v`: one `x_j`, a read-once circuit, `c_x ≤ 2` on `S - {j}`
    obtain ⟨j, hj⟩ := hX
    have hlt' : D'.card < D.card := by
      rw [hD']
      exact card_lt_card (filter_ssubset.mpr ⟨.x j, hj, by simp [Inp.isX]⟩)
    have hex0 : ∑ q ∈ D.disjSum U, (c.fanout U q - 1) = 0 := by omega
    obtain ⟨-, -, hDv', -⟩ := cover_tight S D' Inp.verts Inp.card_verts_le hcov' (by omega)
    have hxuniq : ∀ j', Inp.x j' ∈ D → j' = j := by
      intro j' hj'
      have hsum := card_filter_add_card_filter_not (s := D) (fun a => a.isX = false)
      rw [← hD'] at hsum
      have hc1 : (D.filter fun a => ¬ (a.isX = false)).card ≤ 1 := by omega
      have m1 : Inp.x j ∈ D.filter fun a => ¬ (a.isX = false) :=
        mem_filter.mpr ⟨hj, by simp [Inp.isX]⟩
      have m2 : Inp.x j' ∈ D.filter fun a => ¬ (a.isX = false) :=
        mem_filter.mpr ⟨hj', by simp [Inp.isX]⟩
      exact Inp.x.inj (card_le_one.mp hc1 _ m2 _ m1)
    have hV : S.erase j ⊆ S := erase_subset j S
    have hxV : ∀ j', Inp.x j' ∈ D → j' ∉ S.erase j := by
      intro j' hj'
      rw [hxuniq j' hj']
      exact notMem_erase j S
    have hK := kraft_live S c hc hU hout hcl hww hw hw' hwD (S.erase j) hV
    have hcx : ∀ x ∈ S.erase j,
        ((D.disjSum U).filter fun i => (famSideL S c w w' (S.erase j) i x).isSome).card ≤ 2 := by
      intro x hx
      have h1 := cx_le S c hU hcl hww hw hw' hwD (S.erase j) hV hxV hx
      have h2 : ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue (tpt w w' x) q = false ∧
          c.Live (tpt w w') (S.erase j) q = true), (c.fanout U q - 1) = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc _ ≤ ∑ q ∈ D.disjSum U, (c.fanout U q - 1) :=
              sum_le_sum_of_subset (filter_subset _ _)
          _ = 0 := hex0
      have h3 : (D.filter fun a => x ∈ a.verts) ⊆ D'.filter fun a => x ∈ a.verts := by
        intro a ha
        rw [mem_filter] at ha ⊢
        refine ⟨hmemD' a ha.1 ?_, ha.2⟩
        cases hax : a.isX
        · rfl
        · exfalso
          obtain ⟨j', rfl⟩ := Inp.isX_eq_true hax
          have e1 := hxuniq j' ha.1
          have e2 : x = j' := by simpa [Inp.verts] using ha.2
          exact (ne_of_mem_erase hx) (e2.trans e1)
      have h4 := card_le_card h3
      have h5 := hDv' x (hV hx)
      omega
    have hlow : ∑ _x ∈ S.erase j, (2⁻¹ : ℚ) ^ 2 ≤ ∑ x ∈ S.erase j, (2⁻¹ : ℚ) ^
        ((D.disjSum U).filter fun i => (famSideL S c w w' (S.erase j) i x).isSome).card :=
      sum_le_sum fun x hx => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcx x hx)
    rw [sum_const, nsmul_eq_mul] at hlow
    have hVc : k ≤ (S.erase j).card + 1 := by
      have := pred_card_le_card_erase (s := S) (a := j)
      omega
    have hVq : (k : ℚ) ≤ ((S.erase j).card : ℚ) + 1 := by exact_mod_cast hVc
    have hkq : (6 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  · -- no `x_j` is read: PROOF.md (α1), (α2) with `R_vl`, (α3), (β), (γ)
    push Not at hX
    have hnox : ∀ a ∈ D, ∀ j, a ≠ .x j := fun a ha j h => hX j (h ▸ ha)
    have hD'eq : D' = D := by
      rw [hD']
      apply filter_true_of_mem
      intro a ha
      cases hax : a.isX
      · rfl
      · obtain ⟨j, rfl⟩ := Inp.isX_eq_true hax
        exact absurd ha (hX j)
    rw [hD'eq] at hcov' hkD'
    have hxV : ∀ (V : Finset (Fin n)) j, Inp.x j ∈ D → j ∉ V := fun V j hj => absurd hj (hX j)
    -- the claim of (γ): a gate of fan-out two is `0` on at most two test triples
    have hZ2 : ∀ g ∈ U, 1 ≤ c.fanout U (.inr g) - 1 →
        (S.filter fun x => c.wireValue (tpt w w' x) (.inr g) = false).card ≤ 2 := by
      intro g hg hexg
      by_contra h3
      push Not at h3
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = S.filter fun x => c.wireValue (tpt w w' x) (.inr g) = false :=
        ⟨_, rfl⟩
      rw [← hZ] at h3
      have hZS : Z ⊆ S := hZ ▸ filter_subset _ _
      have hgD : c.fanout U (.inr g) - 1 ≤ ∑ q ∈ D.disjSum U, (c.fanout U q - 1) :=
        single_le_sum (f := fun q => c.fanout U q - 1) (fun _ _ => Nat.zero_le _)
          (inr_mem_disjSum.mpr hg)
      obtain ⟨-, -, hDv, -⟩ := cover_tight S D Inp.verts Inp.card_verts_le hcov' (by omega)
      have hother : ∀ q ∈ D.disjSum U, q ≠ .inr g → c.fanout U q - 1 = 0 := by
        intro q hq hne
        have hsub : ({q, .inr g} : Finset (Inp n ⊕ ℕ)) ⊆ D.disjSum U := by
          intro r hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hq
          · exact inr_mem_disjSum.mpr hg
        have h1 := sum_le_sum_of_subset (f := fun q => c.fanout U q - 1) hsub
        rw [sum_pair hne] at h1
        omega
      have hgdead : c.Live (tpt w w') Z (.inr g) = false := by
        rw [Dag.live_eq_false_iff]
        intro y hy
        rw [hZ] at hy
        exact (mem_filter.mp hy).2
      have hinlive : ∀ x ∈ Z, ∀ a ∈ D, tpt w w' x a = false →
          c.Live (tpt w w') Z (.inl a) = true := by
        intro x _ a ha _
        by_contra hl
        rw [Bool.not_eq_true, Dag.live_eq_false_iff] at hl
        have hsub : Z ⊆ a.verts := by
          intro y hy
          have hyS := hZS hy
          exact Inp.mem_verts_of_val_false (hnox a ha) (hneS y hyS).1 (hneS y hyS).2 hww
            (hwD a ha).1 (hwD a ha).2 (hl y hy)
        have := (card_le_card hsub).trans (Inp.card_verts_le a)
        omega
      have hK := kraft_live S c hc hU hout hcl hww hw hw' hwD Z hZS
      have hcx : ∀ x ∈ Z,
          ((D.disjSum U).filter fun i => (famSideL S c w w' Z i x).isSome).card ≤ 1 := by
        intro x hx
        have h1 := cx_le S c hU hcl hww hw hw' hwD Z hZS (hxV Z) hx
        have h2 : ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue (tpt w w' x) q = false ∧
            c.Live (tpt w w') Z q = true), (c.fanout U q - 1) = 0 := by
          apply sum_eq_zero
          intro q hq
          rw [mem_filter] at hq
          apply hother q hq.1
          rintro rfl
          rw [hgdead] at hq
          exact Bool.noConfusion hq.2.2
        have hxg : c.wireValue (tpt w w' x) (.inr g) = false := by
          rw [hZ] at hx
          exact (mem_filter.mp hx).2
        have h3 : 0 < (U.filter fun g' => c.wireValue (tpt w w' x) (.inr g') = false ∧
            c.Live (tpt w w') Z (.inr g') = false ∧
            ∃ b, c.wireValue (tpt w w' x) (c.opnd g' b) = false ∧
              c.Live (tpt w w') Z (c.opnd g' b) = true).card := by
          apply card_pos.mpr
          obtain ⟨g', hg', h0', hl', b, hb0, hbl⟩ := c.exists_dead_slot hU hcl (tpt w w') Z
            (tpt w w' x) (fun a ha h0 => hinlive x hx a ha h0) g hg hxg hgdead
          exact ⟨g', mem_filter.mpr ⟨hg', h0', hl', b, hb0, hbl⟩⟩
        have h4 := hDv x (hZS hx)
        omega
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_17
      have hlow : ∑ _x ∈ Z, (2⁻¹ : ℚ) ^ 1 ≤ ∑ x ∈ Z, (2⁻¹ : ℚ) ^
          ((D.disjSum U).filter fun i => (famSideL S c w w' Z i x).isSome).card :=
        sum_le_sum fun x hx => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcx x hx)
      rw [sum_const, nsmul_eq_mul] at hlow
      have h3' : 3 ≤ Z.card := h3
      have hZq : (3 : ℚ) ≤ Z.card := by exact_mod_cast h3'
      linarith
    -- the main count over `V = S`: `∑ c_x ≤ 2|D| + 2 · excess ≤ 2k + 2`
    have hK := kraft_live S c hc hU hout hcl hww hw hw' hwD S (subset_refl S)
    have hcx : ∀ x ∈ S,
        ((D.disjSum U).filter fun i => (famSideL S c w w' S i x).isSome).card ≤
          (D.filter fun a => x ∈ a.verts).card +
          ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue (tpt w w' x) q = false ∧
            c.Live (tpt w w') S q = true), (c.fanout U q - 1) :=
      fun x hx => le_trans (Nat.le_add_right _ _)
        (cx_le S c hU hcl hww hw hw' hwD S (subset_refl S) (hxV S) hx)
    have hsum1 : ∑ x ∈ S, (D.filter fun a => x ∈ a.verts).card ≤ 2 * D.card := by
      have hdc : ∑ x ∈ S, (D.filter fun a => x ∈ a.verts).card =
          ∑ a ∈ D, (S.filter fun x => x ∈ a.verts).card := by
        simp only [card_filter]
        exact sum_comm
      rw [hdc, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun a _ =>
        (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans (Inp.card_verts_le a)
    have hsum2 : ∑ x ∈ S, ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue (tpt w w' x) q = false ∧
          c.Live (tpt w w') S q = true), (c.fanout U q - 1) ≤
        2 * ∑ q ∈ D.disjSum U, (c.fanout U q - 1) := by
      simp_rw [sum_filter]
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro q hq
      rw [← sum_filter, sum_const, smul_eq_mul]
      rcases Nat.eq_zero_or_pos (c.fanout U q - 1) with h0 | hpos
      · rw [h0]
        simp
      · apply Nat.mul_le_mul_right
        rcases mem_disjSum.mp hq with ⟨a, ha, rfl⟩ | ⟨g, hg, rfl⟩
        · calc _ ≤ a.verts.card := card_le_card (fun x hx => by
                have hx' := mem_filter.mp hx
                exact Inp.mem_verts_of_val_false (hnox a ha) (hneS x hx'.1).1 (hneS x hx'.1).2
                  hww (hwD a ha).1 (hwD a ha).2 hx'.2.1)
            _ ≤ 2 := Inp.card_verts_le a
        · calc _ ≤ (S.filter fun x => c.wireValue (tpt w w' x) (.inr g) = false).card :=
                card_le_card (fun x hx => by
                  have hx' := mem_filter.mp hx
                  exact mem_filter.mpr ⟨hx'.1, hx'.2.1⟩)
            _ ≤ 2 := hZ2 g hg hpos
    have hsum : ∑ x ∈ S, ((D.disjSum U).filter fun i => (famSideL S c w w' S i x).isSome).card ≤
        2 * k + 2 := by
      have h1 := sum_le_sum hcx
      rw [sum_add_distrib] at h1
      omega
    have harith : (4 * (S.card : ℚ) - ∑ x ∈ S,
          (((D.disjSum U).filter fun i => (famSideL S c w w' S i x).isSome).card : ℚ)) / 8 ≤
        ∑ x ∈ S, (2⁻¹ : ℚ) ^
          ((D.disjSum U).filter fun i => (famSideL S c w w' S i x).isSome).card :=
      sum_pow_half_ge S _
    have hsumq : (∑ x ∈ S, (((D.disjSum U).filter fun i =>
        (famSideL S c w w' S i x).isSome).card : ℚ)) ≤ 2 * k + 2 := by
      exact_mod_cast hsum
    rw [hS] at harith
    have hkq : (6 : ℚ) ≤ k := by exact_mod_cast hk
    linarith

/-- **sp431 Theorem 3 (PROOF.md Section 10).** For `k ≥ 6` and `n ≥ 3k`, a monotone circuit
over the inputs of model 2 that is correct on all triples has at least `k + 1` gates. -/
theorem triple_lower_bound_k1 {k : ℕ} (hk : 6 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) : k + 1 ≤ c.size := by
  have h := triple_lower_bound_k1_dag hk hn S hS c.toDag (by rw [Circ.toDag_eval]; exact hc)
  rwa [Circ.toDag_size] at h

/-- **Lb2 range for `k ≥ 6`.** For `k ≥ 6` and `n ≥ 3k` the least size of a monotone circuit
over the inputs of model 2 that is correct on all triples lies in `[k + 1, 2k - 5 + k % 2]`. -/
theorem triple_size_bounds_k1 {k : ℕ} (hk : 6 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k + 1 ≤ b ∧ b ≤ 2 * k - 5 + k % 2 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_pairstep_exact (by omega) S hS
  exact ⟨triple_lower_bound_k1 hk hn S hS c hc, hs' ▸ hb.2 ⟨c', hc', rfl⟩⟩

/-- Lb2 range for `k ≥ 6`, gate-list model. -/
theorem triple_size_bounds_k1_dag {k : ℕ} (hk : 6 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k + 1 ≤ b ∧ b ≤ 2 * k - 5 + k % 2 := by
  obtain ⟨c, hc, rfl⟩ := hb.1
  obtain ⟨c', hc', hs'⟩ := triple_upper_bound_pairstep_exact_dag (by omega) S hS
  exact ⟨triple_lower_bound_k1_dag hk hn S hS c hc, hs' ▸ hb.2 ⟨c', hc', rfl⟩⟩

/-- **Lb2(6) = 7** (sp424's value, here from Theorem 3 and the pair-step chain): for `|S| = 6`
and `n ≥ 18` the least size of a circuit correct on all triples is `7`. -/
theorem triple_size_exact_six (S : Finset (Fin n)) (hS : S.card = 6) (hn : 18 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 7 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact (k := 6) (by omega) S hS
  refine ⟨⟨c, hc, by rw [hs]⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound_k1 (k := 6) le_rfl (by omega) S hS c' hc'

/-- Lb2(6) = 7, gate-list model. -/
theorem triple_size_exact_six_dag (S : Finset (Fin n)) (hS : S.card = 6) (hn : 18 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 7 := by
  obtain ⟨c, hc, hs⟩ := triple_upper_bound_pairstep_exact_dag (k := 6) (by omega) S hS
  refine ⟨⟨c, hc, by rw [hs]⟩, ?_⟩
  rintro s ⟨c', hc', rfl⟩
  exact triple_lower_bound_k1_dag (k := 6) le_rfl (by omega) S hS c' hc'

end GlueSlices

#print axioms GlueSlices.Dag.card_sideL_le
#print axioms GlueSlices.Dag.exists_dead_slot
#print axioms GlueSlices.Dag.sum_fanout_le
#print axioms GlueSlices.kraft_live
#print axioms GlueSlices.cx_le
#print axioms GlueSlices.exists_fresh_pair_k1
#print axioms GlueSlices.triple_lower_bound_k1_dag
#print axioms GlueSlices.triple_lower_bound_k1
#print axioms GlueSlices.triple_size_bounds_k1
#print axioms GlueSlices.triple_size_bounds_k1_dag
#print axioms GlueSlices.triple_size_exact_six
#print axioms GlueSlices.triple_size_exact_six_dag

/-! ## sp449: Lb2(k) ≥ k + log₂ k - 3 (sp448 PROOF.md Theorem A)

Stated without logarithms as `k ≤ 2 ^ (size + 3 - k)`. With `W` the vertices `v ∈ S` whose
`x_v` is read, `V = S \ W`, `m = |V|`, `w = |W|`, `D` the read inputs and `E` the fan-out excess:
* Lemma S (PROOF.md 1.4): the read inputs other than `x_j` cover `S` (`triple_cover`), and each
  `x_v`, `v ∈ W`, is one more input, so `|D| ≥ k + w`;
* (2.1): `∑_{x ∈ V} c_x ≤ 2|D| + m · E` (`cx_le`), with `E + |D| ≤ size + 1`
  (`Dag.sum_fanout_le`, (1.1));
* Kraft on `V` (`kraft_live`) and AM-GM: `m ^ m ≤ 2 ^ (∑_{x ∈ V} c_x)`;
* `m ≥ 6`: `(m + w) ^ m ≤ 3 ^ w · m ^ m ≤ 2 ^ (w (m - 4)) · m ^ m ≤ 2 ^ (m (size + 3 - k))`;
  `m ≤ 5`: `size ≥ k + w - 1` (2.3 (i)) is enough. -/

namespace GlueSlices

open Finset

variable {n : ℕ}

/-- AM-GM for a Kraft sum: if `∑_{x ∈ V} 2^(-f x) ≤ 1` then `|V| ^ |V| ≤ 2 ^ (∑_{x ∈ V} f x)`. -/
theorem card_pow_le_two_pow_sum {α : Type} (V : Finset α) (f : α → ℕ)
    (h : ∑ x ∈ V, (2⁻¹ : ℚ) ^ f x ≤ 1) : V.card ^ V.card ≤ 2 ^ (∑ x ∈ V, f x) := by
  rcases Nat.eq_zero_or_pos V.card with h0 | hpos
  · rw [h0, pow_zero]
    exact Nat.one_le_two_pow
  have hR : ∑ x ∈ V, (2⁻¹ : ℝ) ^ f x ≤ 1 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hm : (0 : ℝ) < V.card := by exact_mod_cast hpos
  have hz : ∀ x ∈ V, (0 : ℝ) ≤ (V.card : ℝ) * (2⁻¹ : ℝ) ^ f x := fun x _ => by positivity
  have key := Real.geom_mean_le_arith_mean_weighted V (fun _ => (V.card : ℝ)⁻¹)
    (fun x => (V.card : ℝ) * (2⁻¹ : ℝ) ^ f x) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hm.ne') hz
  have hrhs : ∑ x ∈ V, (V.card : ℝ)⁻¹ * ((V.card : ℝ) * (2⁻¹ : ℝ) ^ f x) =
      ∑ x ∈ V, (2⁻¹ : ℝ) ^ f x :=
    sum_congr rfl fun x _ => inv_mul_cancel_left₀ hm.ne' _
  rw [hrhs, Real.finsetProd_rpow V _ hz] at key
  have hP : ∏ x ∈ V, ((V.card : ℝ) * (2⁻¹ : ℝ) ^ f x) ≤ 1 := by
    by_contra hc
    push Not at hc
    have := Real.one_lt_rpow hc (inv_pos.mpr hm)
    linarith
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, inv_pow] at hP
  have h2 : (0 : ℝ) < 2 ^ (∑ x ∈ V, f x) := by positivity
  rw [← div_eq_mul_inv, div_le_one h2] at hP
  exact_mod_cast hP

/-- `(m + w) ^ m ≤ 3 ^ w · m ^ m`, from `(1 + w / m) ^ m ≤ e ^ w`. -/
theorem add_pow_le_three_pow_mul (m w : ℕ) : (m + w) ^ m ≤ 3 ^ w * m ^ m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp only [pow_zero, mul_one]
    exact Nat.one_le_pow _ _ (by norm_num)
  have hm : (0 : ℝ) < m := by exact_mod_cast hpos
  have h1 : (m : ℝ) + w ≤ m * Real.exp (w / m) := by
    have := Real.add_one_le_exp ((w : ℝ) / m)
    calc (m : ℝ) + w = m * ((w : ℝ) / m + 1) := by field_simp; ring
      _ ≤ m * Real.exp (w / m) := mul_le_mul_of_nonneg_left this hm.le
  have h2 : ((m : ℝ) + w) ^ m ≤ (m * Real.exp (w / m)) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  have h3 : Real.exp ((w : ℝ) / m) ^ m = Real.exp 1 ^ w := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4 : Real.exp 1 ^ w ≤ (3 : ℝ) ^ w :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le w
  have h5 : ((m : ℝ) + w) ^ m ≤ 3 ^ w * (m : ℝ) ^ m := by
    calc ((m : ℝ) + w) ^ m ≤ (m * Real.exp (w / m)) ^ m := h2
      _ = (m : ℝ) ^ m * Real.exp 1 ^ w := by rw [mul_pow, h3]
      _ ≤ (m : ℝ) ^ m * 3 ^ w := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 3 ^ w * (m : ℝ) ^ m := mul_comm _ _
  exact_mod_cast h5

private theorem wm__gh_jkivilin_7a0f616c_17 : True := trivial

theorem two_mul_le_two_pow (a : ℕ) : 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : 0 < 2 ^ a := pow_pos (by norm_num) a
    rw [pow_succ]
    omega

/-- **PROOF.md Lemma F** (freshness) for read sets with `2|D| + 4 ≤ n` and `|D| + k + 2 ≤ n`:
either at least `k - 2` vertices of `S` are mentioned, and then `S` and the mentioned vertices
leave two out, or three vertices of `S` are not, which contradicts correctness. -/
theorem exists_fresh_pair_gen {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) (F : (Inp n → Bool) → Bool) (hc : TripleCorrectFn S F)
    (D : Finset (Inp n)) (hD1 : 2 * D.card + 4 ≤ n) (hD2 : D.card + k + 2 ≤ n)
    (hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      F inp = true → F inp' = true) :
    ∃ w w' : Fin n, w ≠ w' ∧ w ∉ S ∧ w' ∉ S ∧ ∀ a ∈ D, w ∉ a.verts ∧ w' ∉ a.verts := by
  classical
  have hMcard : (D.biUnion Inp.verts).card ≤ D.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun a _ => a.card_verts_le)
  have hM : ∀ a ∈ D, ∀ v ∈ a.verts, v ∈ D.biUnion Inp.verts :=
    fun a ha v hv => mem_biUnion.mpr ⟨a, ha, hv⟩
  by_cases h2 : k - 2 ≤ (S ∩ D.biUnion Inp.verts).card
  · have h1 := card_union_add_card_inter S (D.biUnion Inp.verts)
    have hcompl : 1 < ((S ∪ D.biUnion Inp.verts)ᶜ).card := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.mp hcompl
    simp only [mem_compl, mem_union, not_or] at hw hw'
    exact ⟨w, w', hww, hw.1, hw'.1, fun a ha =>
      ⟨fun h => hw.2 (hM a ha w h), fun h => hw'.2 (hM a ha w' h)⟩⟩
  · exfalso
    push Not at h2
    have h3 : 2 < (S \ D.biUnion Inp.verts).card := by
      have := card_sdiff_add_card_inter S (D.biUnion Inp.verts)
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := two_lt_card.mp h3
    rw [mem_sdiff] at hp₁ hp₂ hp₃
    have hX : (univ.filter fun j : Fin n => Inp.x j ∈ D).card ≤ D.card := by
      have hsub : (univ.filter fun j : Fin n => Inp.x j ∈ D).image Inp.x ⊆ D := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hj).2
      have hinj := card_image_of_injective (univ.filter fun j : Fin n => Inp.x j ∈ D)
        (fun i j (h : Inp.x i = Inp.x j) => Inp.x.inj h)
      have := card_le_card hsub
      omega
    have hcompl : 1 < ((S ∪ univ.filter fun j : Fin n => Inp.x j ∈ D)ᶜ).card := by
      have := card_union_le S (univ.filter fun j : Fin n => Inp.x j ∈ D)
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hcompl
    simp only [mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hy hz
    have hp₁y : p₁ ≠ y := fun h => hy.1 (h ▸ hp₁.1)
    have hp₁z : p₁ ≠ z := fun h => hz.1 (h ▸ hp₁.1)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp448/lean/GlueSlicesK4.lean · wm__gh_jkivilin_7a0f616c_18
    have hc3 : ({p₁, p₂, p₃} : Finset (Fin n)).card = 3 :=
      card_eq_three.mpr ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
    have hg : F (fun a => a.val {p₁, y, z}) = true := by
      rw [hc _ (card_eq_three.mpr ⟨p₁, y, z, hp₁y, hp₁z, hyz, rfl⟩)]
      have hsub : ({p₁, y, z} : Finset (Fin n)) ∩ S ⊆ {p₁} := by
        intro v hv
        simp only [mem_inter, mem_insert, mem_singleton] at hv ⊢
        rcases hv with ⟨rfl | rfl | rfl, hv⟩
        · rfl
        · exact absurd hv hy.1
        · exact absurd hv hz.1
      simpa using card_le_card hsub
    have hb : F (fun a => a.val {p₁, p₂, p₃}) = false := by
      rw [← Bool.not_eq_true, hc _ hc3]
      have hsub : ({p₁, p₂, p₃} : Finset (Fin n)) ⊆ S := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp₁.1
        · exact hp₂.1
        · exact hp₃.1
      rw [inter_eq_left.mpr hsub, hc3]
      omega
    obtain ⟨a, ha, hag, hab⟩ := exists_separating_input hmono hg hb
    by_cases hax : ∃ j, a = .x j
    · obtain ⟨j, rfl⟩ := hax
      simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at hag
      rcases hag with e | e | e
      · exact hp₁.2 (hM _ ha _ (by simp [Inp.verts, e]))
      · exact hy.2 (e ▸ ha)
      · exact hz.2 (e ▸ ha)
    · push Not at hax
      have hd : Disjoint ({p₁, p₂, p₃} : Finset (Fin n)) a.verts := by
        rw [disjoint_left]
        intro v hv hva
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp₁.2 (hM a ha _ hva)
        · exact hp₂.2 (hM a ha _ hva)
        · exact hp₃.2 (hM a ha _ hva)
      rw [Inp.val_of_disjoint a hax hc3 hd] at hab
      exact Bool.noConfusion hab

/-! ### Theorem A -/

/-- **sp448 Theorem A (PROOF.md Section 2), gate-list model.** For `k ≥ 5` and `n ≥ 3k`, a
monotone circuit over the inputs of model 2 that is correct on all triples has `g` gates with
`k ≤ 2 ^ (g + 3 - k)`, i.e. `g ≥ k + log₂ k - 3`. -/
theorem triple_lower_bound_log_dag {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k ≤ 2 ^ (c.size + 3 - k) := by
  classical
  have hgk : k ≤ c.size := triple_lower_bound_k_dag hk hn S hS c hc
  obtain ⟨a, ha⟩ : ∃ a, a = c.size + 3 - k := ⟨_, rfl⟩
  rw [← ha]
  have hag : a + k = c.size + 3 := by omega
  by_contra hlt
  push Not at hlt
  have h2a := two_mul_le_two_pow a
  have h8 : 8 ≤ 2 ^ a :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- (1.1): the used part, `E + |D| ≤ |U| + 1 ≤ size + 1`
  obtain ⟨D, U, hU, hout, hcl, hmin⟩ := c.exists_used
  have hUs : U.card ≤ c.size := by
    have h := card_le_card (show U ⊆ range c.size from fun g hg => mem_range.mpr (hU g hg))
    rwa [card_range] at h
  have hDU := c.card_used_le hmin
  have hexc := c.sum_fanout_le hcl hmin
  have hmono : ∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = true → inp' a = true) →
      c.eval inp = true → c.eval inp' = true :=
    fun inp inp' h => c.used_mono hU hcl inp inp' h _ hout
  -- Lemma F: `2a ≤ 2 ^ a < k` and `|D| ≤ a + k - 2`
  obtain ⟨w, w', hww, hw, hw', hwD⟩ :=
    exists_fresh_pair_gen (by omega) S hS c.eval hc D (by omega) (by omega) hmono
  -- Lemma S: the servers are never `x_j`; the other inputs `D'` cover `S`
  have hsrv : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D, v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false :=
    fun i hi v hv hiv => exists_server hc hmono hww hw hw' hwD hi hv hiv
  obtain ⟨D', hD'⟩ : ∃ D', D' = D.filter fun a => a.isX = false := ⟨_, rfl⟩
  have hmemD' : ∀ a ∈ D, a.isX = false → a ∈ D' := fun a ha h => by
    rw [hD']
    exact mem_filter.mpr ⟨ha, h⟩
  have hsrv' : ∀ i ∈ S, ∀ v ∈ S, i ≠ v → ∃ a ∈ D', v ∈ a.verts ∧
      a.val {i, w, w'} = true ∧ a.val {i, v, w} = false := by
    intro i hi v hv hiv
    obtain ⟨a, ha, hva, h1, h2⟩ := hsrv i hi v hv hiv
    refine ⟨a, hmemD' a ha ?_, hva, h1, h2⟩
    cases hax : a.isX
    · rfl
    · exfalso
      obtain ⟨j, rfl⟩ := Inp.isX_eq_true hax
      simp only [Inp.verts, mem_singleton] at hva
      subst hva
      simp only [Inp.val, decide_eq_true_eq, mem_insert, mem_singleton] at h1
      rcases h1 with e | e | e
      · exact hiv e.symm
      · exact hw (e ▸ hv)
      · exact hw' (e ▸ hv)
  have hD'D : D' ⊆ D := by
    rw [hD']
    exact filter_subset _ _
  have hwD' : ∀ a ∈ D', w ∉ a.verts ∧ w' ∉ a.verts := fun a ha => hwD a (hD'D ha)
  have hcov' := triple_cover (by omega) S hS D' hww hw hw' hwD' hsrv'
  have hkD' : S.card ≤ D'.card := card_le_of_cover S D' Inp.verts Inp.card_verts_le hcov'
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin n), W = S.filter fun v => Inp.x v ∈ D := ⟨_, rfl⟩
  have hDW : k + W.card ≤ D.card := by
    have hsub : W.image Inp.x ⊆ D.filter fun a => ¬ (a.isX = false) := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
      rw [hW] at hv
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2, by simp [Inp.isX]⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective W (fun i j (h : Inp.x i = Inp.x j) => Inp.x.inj h)] at h1
    have h2 := card_filter_add_card_filter_not (s := D) (fun a => a.isX = false)
    rw [← hD'] at h2
    omega
  -- the vertex set `V = S \ W` of the Kraft count: no `x_j` with `j ∈ V` is read
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin n), V = S \ W := ⟨_, rfl⟩
  have hVS : V ⊆ S := hV ▸ sdiff_subset
  have hWS : W ⊆ S := hW ▸ filter_subset _ _
  have hVW : V.card + W.card = k := by
    rw [hV, card_sdiff_add_card_eq_card hWS, hS]
  have hxV : ∀ j, Inp.x j ∈ D → j ∉ V := by
    intro j hj hjV
    rw [hV, mem_sdiff] at hjV
    exact hjV.2 (hW ▸ mem_filter.mpr ⟨hjV.1, hj⟩)
  have hgW : k + W.card ≤ c.size + 1 := by omega
  rcases Nat.lt_or_ge V.card 6 with hm | hm
  · -- `m ≤ 5`: `a ≥ w + 2 ≥ k - 3`
    omega
  · -- `m ≥ 6`: Kraft on `V`, AM-GM, (2.1) and `(m + w) ^ m ≤ 3 ^ w · m ^ m`
    have hK := kraft_live S c hc hU hout hcl hww hw hw' hwD V hVS
    have hAM := card_pow_le_two_pow_sum V
      (fun x => ((D.disjSum U).filter fun i => (famSideL S c w w' V i x).isSome).card) hK
    have hcx : ∀ x ∈ V, ((D.disjSum U).filter fun i => (famSideL S c w w' V i x).isSome).card ≤
        (D.filter fun a => x ∈ a.verts).card + ∑ q ∈ D.disjSum U, (c.fanout U q - 1) := by
      intro x hx
      have h1 := cx_le S c hU hcl hww hw hw' hwD V hVS hxV hx
      have h2 : ∑ q ∈ (D.disjSum U).filter (fun q => c.wireValue (tpt w w' x) q = false ∧
          c.Live (tpt w w') V q = true), (c.fanout U q - 1) ≤
          ∑ q ∈ D.disjSum U, (c.fanout U q - 1) :=
        sum_le_sum_of_subset (filter_subset _ _)
      omega
    have hsum1 : ∑ x ∈ V, (D.filter fun a => x ∈ a.verts).card ≤ 2 * D.card := by
      have hdc : ∑ x ∈ V, (D.filter fun a => x ∈ a.verts).card =
          ∑ a ∈ D, (V.filter fun x => x ∈ a.verts).card := by
        simp only [card_filter]
        exact sum_comm
      rw [hdc, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun a _ =>
        (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans (Inp.card_verts_le a)
    have hsum : ∑ x ∈ V, ((D.disjSum U).filter fun i => (famSideL S c w w' V i x).isSome).card ≤
        2 * D.card + V.card * ∑ q ∈ D.disjSum U, (c.fanout U q - 1) := by
      have h1 := sum_le_sum hcx
      rw [sum_add_distrib, sum_const, smul_eq_mul] at h1
      omega
    obtain ⟨p, hp⟩ : ∃ p, V.card = p + 6 := ⟨V.card - 6, by omega⟩
    generalize ∑ x ∈ V, ((D.disjSum U).filter fun i => (famSideL S c w w' V i x).isSome).card = σ
      at hAM hsum
    generalize ∑ q ∈ D.disjSum U, (c.fanout U q - 1) = E at hsum hexc
    rw [hp] at hAM hsum hVW
    have e1 : (p + 6) * E + (p + 6) * D.card ≤ (p + 6) * (a + p + W.card + 4) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have e2 : (p + 4) * (p + 6 + 2 * W.card) ≤ (p + 4) * D.card :=
      Nat.mul_le_mul_left _ (by omega)
    have hexp : σ + W.card * (p + 2) ≤ (p + 6) * a := by nlinarith
    have hpow1 : (p + 6) ^ (p + 6) * 2 ^ (W.card * (p + 2)) ≤ (2 ^ a) ^ (p + 6) := by
      calc (p + 6) ^ (p + 6) * 2 ^ (W.card * (p + 2)) ≤ 2 ^ σ * 2 ^ (W.card * (p + 2)) :=
            Nat.mul_le_mul_right _ hAM
        _ = 2 ^ (σ + W.card * (p + 2)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ ((p + 6) * a) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = (2 ^ a) ^ (p + 6) := by rw [← pow_mul, mul_comm]
    have h3 : 3 ^ W.card ≤ 2 ^ (W.card * (p + 2)) := by
      rw [mul_comm, pow_mul]
      apply Nat.pow_le_pow_left
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow2 : k ^ (p + 6) ≤ (2 ^ a) ^ (p + 6) := by
      calc k ^ (p + 6) = (p + 6 + W.card) ^ (p + 6) := by rw [hVW]
        _ ≤ 3 ^ W.card * (p + 6) ^ (p + 6) := add_pow_le_three_pow_mul (p + 6) W.card
        _ ≤ 2 ^ (W.card * (p + 2)) * (p + 6) ^ (p + 6) := Nat.mul_le_mul_right _ h3
        _ = (p + 6) ^ (p + 6) * 2 ^ (W.card * (p + 2)) := mul_comm _ _
        _ ≤ (2 ^ a) ^ (p + 6) := hpow1
    have := (Nat.pow_le_pow_iff_left (by omega : p + 6 ≠ 0)).mp hpow2
    omega

/-- **sp448 Theorem A (PROOF.md Section 2).** For `k ≥ 5` and `n ≥ 3k`, a monotone circuit
over the inputs of model 2 that is correct on all triples has `g` gates with
`k ≤ 2 ^ (g + 3 - k)`. -/
theorem triple_lower_bound_log {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k ≤ 2 ^ (c.size + 3 - k) := by
  have h := triple_lower_bound_log_dag hk hn S hS c.toDag (by rw [Circ.toDag_eval]; exact hc)
  rwa [Circ.toDag_size] at h

/-- Theorem A with the logarithm, gate-list model: `size ≥ k + ⌈log₂ k⌉ - 3`. -/
theorem triple_lower_bound_clog_dag {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k + Nat.clog 2 k ≤ c.size + 3 := by
  have h1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr
    (triple_lower_bound_log_dag hk hn S hS c hc)
  have h2 := triple_lower_bound_k_dag hk hn S hS c hc
  omega

/-- Theorem A with the logarithm: `size ≥ k + ⌈log₂ k⌉ - 3`. -/
theorem triple_lower_bound_clog {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k + Nat.clog 2 k ≤ c.size + 3 := by
  have h := triple_lower_bound_clog_dag hk hn S hS c.toDag (by rw [Circ.toDag_eval]; exact hc)
  rwa [Circ.toDag_size] at h

end GlueSlices

#print axioms GlueSlices.card_pow_le_two_pow_sum
#print axioms GlueSlices.add_pow_le_three_pow_mul
#print axioms GlueSlices.two_mul_le_two_pow
#print axioms GlueSlices.exists_fresh_pair_gen
#print axioms GlueSlices.triple_lower_bound_log_dag
#print axioms GlueSlices.triple_lower_bound_log
#print axioms GlueSlices.triple_lower_bound_clog_dag
#print axioms GlueSlices.triple_lower_bound_clog

-- End of pathfinding/sp448/lean/GlueSlicesK4.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7a0f616c
