import Mathlib

/-
  pathfinding/sp409/lean/GlueLowerBound.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_0942362d.
-/

/-!
# The glue circuit for `K_n` minus `S` needs `C(k,2) - 1` gates (sp406, Theorem 1)

Setting (sp371 model 2 at weight 2; sp401, sp402, sp406): `n` vertices, `S` a set of `k` of
them. A point is a set `p` of vertices. The free inputs are
`x_j`, `P_j = Thr_2(x - x_j)`, `Q_j = Thr_3(x - x_j)`, `T = Thr_3(x)` and
`U_jl, R_jl, V_jl = Thr_1, Thr_2, Thr_3` of `x` minus `x_j, x_l` (`j < l`).
The target is `1` on a pair iff the pair avoids `S`, and `1` on a triple iff the triple has
at most one element of `S`.

Circuits are monotone: AND/OR gates of fan-in 2 over the inputs above, gates shared freely,
size = number of gates. Two models are given, with the same theorems in each:
`Circ` (a straight-line program: "add a gate on two existing wires, continue") and `Dag`
(gates `0, …, s - 1`, each reading inputs or earlier gates).

Main results (`S.card = k`):
* `glue_lower_bound`, `glue_lower_bound_dag`: if `k ^ 2 ≤ n`, every circuit that agrees with
  the target on all pairs and all triples has at least `C(k,2) - 1` gates.
* `glueCircuit_correct`, `glueCircuit_size`, `glueDag_correct`, `glueDag_size`: for `2 ≤ k`
  the AND of all `R_il`, `i < l` in `S`, is correct on both slices and has `C(k,2) - 1`
  gates.
* `glue_size_exact`, `glue_size_exact_dag`: for `2 ≤ k` and `k ^ 2 ≤ n` the least size is
  exactly `C(k,2) - 1`.

The proof follows sp406: `lower_bound_of_read_set` is the counting argument, with the
circuit entering only through `exists_read_set` (a circuit with `s` gates is a monotone
function of at most `s + 1` inputs).
-/

namespace GlueLowerBound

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
  rw [sdiff_singleton_eq_erase, card_erase_of_mem h]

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

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp409/lean/GlueLowerBound.lean · wm__gh_jkivilin_0942362d_1
private theorem wm__gh_jkivilin_0942362d_1 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp409/lean/GlueLowerBound.lean · wm__gh_jkivilin_0942362d_2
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

private theorem wm__gh_jkivilin_0942362d_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp409/lean/GlueLowerBound.lean · wm__gh_jkivilin_0942362d_3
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

private theorem wm__gh_jkivilin_0942362d_3 : True := trivial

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

/-- The instance `k = 5`, `n = 25`: at least `9` gates. -/
example (S : Finset (Fin 25)) (hS : S.card = 5) (c : Dag (Inp 25)) (hc : DagCorrect S c) :
    9 ≤ c.size :=
  glue_lower_bound_dag (k := 5) (by norm_num) S hS c hc

end GlueLowerBound

#print axioms GlueLowerBound.glue_lower_bound
#print axioms GlueLowerBound.glueCircuit_correct
#print axioms GlueLowerBound.glueCircuit_size
#print axioms GlueLowerBound.glue_size_exact
#print axioms GlueLowerBound.glue_lower_bound_dag
#print axioms GlueLowerBound.glueDag_correct
#print axioms GlueLowerBound.glueDag_size
#print axioms GlueLowerBound.glue_size_exact_dag

-- End of pathfinding/sp409/lean/GlueLowerBound.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_0942362d
