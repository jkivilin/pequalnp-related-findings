import Mathlib

/-
  three-colouring-circuits/lean/ThreeColouring.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_03198308.
-/

/-!
The circuit and formula definitions that follow are those of the pequalnp.com project
(github.com/open-goat/pequalnp-proofs, Apache 2.0).
-/

namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

end PEqualNP.CircuitLowerBounds

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

/-- The Boolean function `f` on `n` inputs has a circuit with at most `s` gates: some circuit
of AND, OR and NOT gates of fan-in at most two, with at most `s` gates, outputs `f x` on every
input `x`. Inputs are not counted. As in `PEqualNP.CircuitLowerBounds`, an output wire that
does not exist reads `false`, so the constant `false` has size zero. -/
def HasCircuitSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

end PEqualNP.MetaComplexity

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

/-- `f` is computed by a de Morgan formula with at most `s` leaves. -/
def HasLeafSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ φ : DMFormula n, φ.leaves ≤ s ∧ ∀ x : Fin n → Bool, φ.eval x = f x

end PEqualNP.MetaComplexity

/-!
# Subexponential circuits for colouring: the pieces of a rectangle

After S. Zhuang, *Dominant Strings for 3-SAT* (2026), Section 3 and Lemma 5, in an abstract form.
For `t` crossing pairs, `∏ j, (A j - B j)` is split into two halves, one for each of the two cuts, and
each half is a sum of at most `2 ^ (t - 1) * 3 ^ (t / 2)` products of letters.
-/

namespace SubexpColouring

open Finset

/-- The dominant sets of positions: fewer than half, or exactly half and without the last position. -/
def Dom (t : ℕ) (last : Fin t) : Finset (Finset (Fin t)) :=
  univ.filter (fun D => 2 * D.card < t ∨ (2 * D.card = t ∧ last ∉ D))

theorem mem_Dom {t : ℕ} {last : Fin t} {D : Finset (Fin t)} :
    D ∈ Dom t last ↔ 2 * D.card < t ∨ (2 * D.card = t ∧ last ∉ D) := by
  simp [Dom]

/-- Exactly one of a set and its complement is dominant. -/
theorem compl_mem_Dom {t : ℕ} {last : Fin t} {D : Finset (Fin t)} : Dᶜ ∈ Dom t last ↔ D ∉ Dom t last := by
  have hc : Dᶜ.card = t - D.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hle : D.card ≤ t := by simpa using Finset.card_le_univ D
  rw [mem_Dom, mem_Dom, hc, Finset.mem_compl]
  constructor
  · rintro (h | ⟨h, h'⟩) (g | ⟨g, g'⟩) <;> first | omega | exact h' g'
  · intro h
    by_cases h1 : 2 * (t - D.card) < t
    · exact Or.inl h1
    · right
      have h2 : ¬ 2 * D.card < t := fun g => h (Or.inl g)
      refine ⟨by omega, fun g => h (Or.inr ⟨by omega, ?_⟩)⟩
      exact g

theorem Dom_down {t : ℕ} {last : Fin t} {D D' : Finset (Fin t)} (hD : D ∈ Dom t last) (hs : D' ⊆ D) :
    D' ∈ Dom t last := by
  have hc := Finset.card_le_card hs
  rw [mem_Dom] at hD ⊢
  by_cases h : 2 * D'.card < t
  · exact Or.inl h
  · rcases hD with g | ⟨g, g'⟩
    · omega
    · have : D' = D := Finset.eq_of_subset_of_card_le hs (by omega)
      rw [this]
      exact Or.inr ⟨g, g'⟩

theorem Dom_card_le {t : ℕ} {last : Fin t} {D : Finset (Fin t)} (hD : D ∈ Dom t last) : D.card ≤ t / 2 := by
  rw [mem_Dom] at hD
  omega

/-- Half of all sets are dominant. -/
theorem card_Dom {t : ℕ} (last : Fin t) : 2 * (Dom t last).card ≤ 2 ^ t := by
  classical
  have hdisj : Disjoint (Dom t last) ((Dom t last).image compl) := by
    rw [Finset.disjoint_left]
    intro D hD hD'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hD'
    exact (compl_mem_Dom.1 hD) hE
  have hcard : ((Dom t last).image compl).card = (Dom t last).card :=
    Finset.card_image_of_injective _ compl_injective
  have := Finset.card_le_univ (Dom t last ∪ (Dom t last).image compl)
  rw [Finset.card_union_of_disjoint hdisj, hcard, Fintype.card_finset, Fintype.card_fin] at this
  omega

variable {R : Type*} [CommRing R]

/-- The product of `t` differences, split into its two dominant halves. -/
theorem prod_sub_split {t : ℕ} (last : Fin t) (A B : Fin t → R) :
    ∏ j, (A j - B j) =
      (∑ D ∈ Dom t last, (∏ j ∈ D, A j) * ∏ j ∈ Dᶜ, (-B j)) +
      ∑ E ∈ Dom t last, (∏ j ∈ E, (-B j)) * ∏ j ∈ Eᶜ, A j := by
  classical
  have h1 : ∏ j, (A j - B j) = ∑ D : Finset (Fin t), (∏ j ∈ D, A j) * ∏ j ∈ Dᶜ, (-B j) := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_add]
    simp [Finset.compl_eq_univ_sdiff]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not univ (fun D => D ∈ Dom t last)]
  congr 1
  · exact Finset.sum_congr (by ext D; simp) (fun _ _ => rfl)
  · refine Finset.sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_
    · intro D hD
      exact compl_mem_Dom.2 (Finset.mem_filter.1 hD).2
    · intro E hE
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← compl_mem_Dom, compl_compl]
      exact hE
    · intro D _; exact compl_compl D
    · intro E _; exact compl_compl E
    · intro D _
      rw [compl_compl, mul_comm]

/-- The letters of a word: `some l` is one of the three own terms, `none` is the shared term. -/
abbrev Letter := Option (Fin 3)

/-- The positions of a word that do not hold the shared letter. -/
def supp {t : ℕ} (ω : Fin t → Letter) : Finset (Fin t) := univ.filter (fun j => ω j ≠ none)

/-- The words whose own letters stand on a dominant set. -/
def Words (t : ℕ) (last : Fin t) : Finset (Fin t → Letter) := univ.filter (fun ω => supp ω ∈ Dom t last)

/-- The value of a letter at a position. -/
def letterVal {t : ℕ} (a : Fin t → Fin 3 → R) (B : Fin t → R) (j : Fin t) : Letter → R
  | some l => a j l
  | none => B j

/-- The coefficient of a letter at a position, for a set `D` of positions that hold the letter `A`. -/
def letterCoef {t : ℕ} (c : R) (D : Finset (Fin t)) (j : Fin t) : Letter → R
  | some _ => if j ∈ D then 1 else 0
  | none => if j ∈ D then c else -1

/-- The coefficient of a word in a dominant half. -/
def domCoef {t : ℕ} (last : Fin t) (c : R) (ω : Fin t → Letter) : R :=
  ∑ D ∈ Dom t last, ∏ j, letterCoef c D j (ω j)

/-- A dominant half is a sum over the words, each a product of letters. -/
theorem dom_expand {t : ℕ} (last : Fin t) (A B : Fin t → R) (a : Fin t → Fin 3 → R) (c : R)
    (hA : ∀ j, A j = ∑ l, a j l + c * B j) :
    ∑ D ∈ Dom t last, (∏ j ∈ D, A j) * ∏ j ∈ Dᶜ, (-B j) =
      ∑ ω ∈ Words t last, domCoef last c ω * ∏ j, letterVal a B j (ω j) := by
  classical
  have hterm : ∀ D : Finset (Fin t), (∏ j ∈ D, A j) * ∏ j ∈ Dᶜ, (-B j) =
      ∑ ω : Fin t → Letter, (∏ j, letterCoef c D j (ω j)) * ∏ j, letterVal a B j (ω j) := by
    intro D
    have h1 : (∏ j ∈ D, A j) * ∏ j ∈ Dᶜ, (-B j) =
        ∏ j, ∑ o : Letter, letterCoef c D j o * letterVal a B j o := by
      rw [← Finset.prod_mul_prod_compl D]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [Fintype.sum_option, hA j]
        simp [letterCoef, hj, letterVal, add_comm]
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [Fintype.sum_option]
        simp [letterCoef, Finset.mem_compl.1 hj, letterVal]
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr (by simp) fun ω _ => ?_
    rw [Finset.prod_mul_distrib]
  -- a word with a nonzero coefficient for D has its own letters inside D
  have hzero : ∀ D (ω : Fin t → Letter), ¬ supp ω ⊆ D → ∏ j, letterCoef c D j (ω j) = 0 := by
    intro D ω h
    obtain ⟨j, hj, hjD⟩ := Finset.not_subset.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have : ω j ≠ none := (Finset.mem_filter.1 hj).2
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 this
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_1
    simp [letterCoef, hjD, hl]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun ω : Fin t → Letter => supp ω ∈ Dom t last)]
  have hrest : ∑ ω ∈ univ.filter (fun ω : Fin t → Letter => ¬ supp ω ∈ Dom t last),
      (∑ D ∈ Dom t last, ∏ j, letterCoef c D j (ω j)) * ∏ j, letterVal a B j (ω j) = 0 := by
    refine Finset.sum_eq_zero fun ω hω => ?_
    have hω' := (Finset.mem_filter.1 hω).2
    have : ∑ D ∈ Dom t last, ∏ j, letterCoef c D j (ω j) = 0 := by
      refine Finset.sum_eq_zero fun D hD => hzero D ω fun hs => hω' (Dom_down hD hs)
    rw [this, zero_mul]
  rw [hrest, add_zero]
  rfl

/-- There are at most `2 ^ (t - 1) * 3 ^ (t / 2)` words: twice their number is at most `2 ^ t * 3 ^ (t / 2)`. -/
theorem card_Words {t : ℕ} (last : Fin t) : 2 * (Words t last).card ≤ 2 ^ t * 3 ^ (t / 2) := by
  classical
  -- a word is given by its support and by a function to three letters that is 0 off the support
  let S : Finset (Fin t) → Finset (Fin t → Fin 3) := fun D =>
    Fintype.piFinset (fun j => if j ∈ D then (univ : Finset (Fin 3)) else {0})
  have hS : ∀ D ∈ Dom t last, (S D).card ≤ 3 ^ (t / 2) := by
    intro D hD
    have : (S D).card = 3 ^ D.card := by
      simp only [S, Fintype.card_piFinset]
      have : ∀ i : Fin t, (if i ∈ D then (univ : Finset (Fin 3)) else {0}).card = if i ∈ D then 3 else 1 := by
        intro i
        split_ifs <;> simp
      simp_rw [this]
      rw [Finset.prod_ite]
      simp
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (Dom_card_le hD)
  let f : (Fin t → Letter) → (Σ _ : Finset (Fin t), Fin t → Fin 3) := fun ω =>
    ⟨supp ω, fun j => (ω j).getD 0⟩
  have hinj : Function.Injective f := by
    intro ω ω' h
    simp only [f, Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2 := eq_of_heq h2
    funext j
    have hj := congrFun h2 j
    have hs : (j ∈ supp ω) ↔ (j ∈ supp ω') := by rw [h1]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    cases h3 : ω j <;> cases h4 : ω' j <;> simp_all
  have hmap : (Words t last).image f ⊆ (Dom t last).sigma S := by
    intro p hp
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hp
    refine Finset.mem_sigma.2 ⟨(Finset.mem_filter.1 hω).2, ?_⟩
    simp only [S, f, Fintype.mem_piFinset]
    intro j
    by_cases hj : j ∈ supp ω
    · simp [hj]
    · have : ω j = none := by
        by_contra h
        exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp [hj, this]
  have h1 : (Words t last).card ≤ ((Dom t last).sigma S).card := by
    rw [← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hmap
  have h2 : ((Dom t last).sigma S).card ≤ (Dom t last).card * 3 ^ (t / 2) := by
    rw [Finset.card_sigma]
    calc ∑ D ∈ Dom t last, (S D).card ≤ ∑ _D ∈ Dom t last, 3 ^ (t / 2) := Finset.sum_le_sum hS
      _ = (Dom t last).card * 3 ^ (t / 2) := by rw [Finset.sum_const, smul_eq_mul]
  have h3 := card_Dom last
  calc 2 * (Words t last).card ≤ 2 * ((Dom t last).card * 3 ^ (t / 2)) := by omega
    _ = (2 * (Dom t last).card) * 3 ^ (t / 2) := by ring
    _ ≤ 2 ^ t * 3 ^ (t / 2) := Nat.mul_le_mul_right _ h3

/-- The number of bits that name a word. -/
def dbits (t : ℕ) : ℕ := t - 1 + (8 * (t / 2) + 4) / 5

private theorem wm__gh_jkivilin_03198308_1 : True := trivial

theorem dbits_le {t : ℕ} (ht : 1 ≤ t) : 5 * dbits t + 1 ≤ 9 * t := by
  unfold dbits
  omega

theorem three_pow_le (k : ℕ) : 3 ^ k ≤ 2 ^ ((8 * k + 4) / 5) := by
  have h1 : (3 ^ k) ^ 5 ≤ (2 ^ ((8 * k + 4) / 5)) ^ 5 := by
    rw [← pow_mul, ← pow_mul]
    calc 3 ^ (k * 5) = 243 ^ k := by rw [mul_comm, pow_mul]; norm_num
      _ ≤ 256 ^ k := Nat.pow_le_pow_left (by norm_num) k
      _ = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ ((8 * k + 4) / 5 * 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1

/-- A word is named by `dbits t` bits. -/
theorem card_Words_le {t : ℕ} (last : Fin t) : (Words t last).card ≤ 2 ^ dbits t := by
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; exact last.elim0
    · exact h
  have h1 := card_Words last
  have h2 := three_pow_le (t / 2)
  have h3 : 2 ^ t = 2 * 2 ^ (t - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h4 : 2 * (Words t last).card ≤ 2 * (2 ^ (t - 1) * 2 ^ ((8 * (t / 2) + 4) / 5)) := by
    calc 2 * (Words t last).card ≤ 2 ^ t * 3 ^ (t / 2) := h1
      _ ≤ 2 ^ t * 2 ^ ((8 * (t / 2) + 4) / 5) := Nat.mul_le_mul_left _ h2
      _ = 2 * (2 ^ (t - 1) * 2 ^ ((8 * (t / 2) + 4) / 5)) := by rw [h3, mul_assoc]
  unfold dbits
  rw [pow_add]
  omega

/-- The inequality behind the fall of the potential: one direction is cheap, the other is not worse. -/
theorem pot_rect (w1 w2 f g : ℕ) (hf : 5 * f ≤ 5 * w1 + 4 * w2) (hg : g ≤ w1 + w2) :
    25 * (f ^ 2 + g ^ 2) ≤ 91 * (w1 ^ 2 + w2 ^ 2) := by
  have h1 : (5 * f) ^ 2 ≤ (5 * w1 + 4 * w2) ^ 2 := Nat.pow_le_pow_left hf 2
  have h2 : g ^ 2 ≤ (w1 + w2) ^ 2 := Nat.pow_le_pow_left hg 2
  zify at h1 h2 ⊢
  nlinarith [sq_nonneg ((4 : ℤ) * w1 - 5 * w2), sq_nonneg ((w1 : ℤ) - w2)]

/-! ### One crossing pair on four bits -/

section bits

variable [Invertible (2 : R)]

/-- The four functions of two bits: equal, different, and each with the sign of the first bit. -/
def chi (R : Type*) [CommRing R] (c : Fin 4) (p q : Bool) : R :=
  match c with
  | 0 => if p = q then 1 else 0
  | 1 => if p = q then 0 else 1
  | 2 => if p = q then (if p then -1 else 1) else 0
  | 3 => if p = q then 0 else (if p then -1 else 1)

theorem half_add_half : (⅟2 : R) + ⅟2 = 1 := by
  rw [← two_mul, mul_invOf_self]

omit [Invertible (2 : R)] in
/-- The uncrossing identity: `[x = v][y = u] = [x = u][y = v] - S`. -/
theorem cross_one (x y u v : Bool) :
    (if x = v ∧ y = u then (1 : R) else 0) = chi R 0 x u * chi R 0 y v - chi R 3 x y * chi R 3 u v := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [chi]

/-- Across the row cut, the vertical pair is three products plus half of the horizontal pair. -/
theorem vert_rows (x y u v : Bool) :
    chi R 0 x u * chi R 0 y v =
      ∑ l : Fin 3, chi R l.castSucc x y * (⅟2 * chi R l.castSucc u v) + ⅟2 * (chi R 3 x y * chi R 3 u v) := by
  have h := half_add_half (R := R)
  cases x <;> cases y <;> cases u <;> cases v <;> simp [chi, Fin.sum_univ_three, h]

/-- The three own terms of the horizontal pair across the column cut. -/
def colTerm (R : Type*) [CommRing R] [Invertible (2 : R)] (l : Fin 3) (x y u v : Bool) : R :=
  match l with
  | 0 => chi R 1 x u * (⅟2 * chi R 1 y v)
  | 1 => chi R 2 x u * (⅟2 * chi R 2 y v)
  | 2 => chi R 3 x u * (-⅟2 * chi R 3 y v)

/-- Across the column cut, minus the horizontal pair is three products minus half of the vertical pair. -/
theorem horiz_cols (x y u v : Bool) :
    -(chi R 3 x y * chi R 3 u v) =
      ∑ l : Fin 3, colTerm R l x y u v + ⅟2 * (-(chi R 0 x u * chi R 0 y v)) := by
  have h := half_add_half (R := R)
  cases x <;> cases y <;> cases u <;> cases v <;> simp [chi, colTerm, Fin.sum_univ_three] <;>
    first | linear_combination (0 : R) * h | linear_combination h

/-- The two parts of a letter across the row cut. -/
def rowTop (R : Type*) [CommRing R] : Letter → Bool → Bool → R
  | some l => chi R l.castSucc
  | none => chi R 3

def rowBot (R : Type*) [CommRing R] [Invertible (2 : R)] : Letter → Bool → Bool → R
  | some l => fun u v => ⅟2 * chi R l.castSucc u v
  | none => chi R 3

/-- The two parts of a letter across the column cut. -/
def colLeft (R : Type*) [CommRing R] : Letter → Bool → Bool → R
  | some 0 => chi R 1
  | some 1 => chi R 2
  | some 2 => chi R 3
  | none => chi R 0

def colRight (R : Type*) [CommRing R] [Invertible (2 : R)] : Letter → Bool → Bool → R
  | some 0 => fun y v => ⅟2 * chi R 1 y v
  | some 1 => fun y v => ⅟2 * chi R 2 y v
  | some 2 => fun y v => -⅟2 * chi R 3 y v
  | none => fun y v => -chi R 0 y v

/-- **The pieces of a rectangle.** The crossing of `t ≥ 1` pairs of wires is a sum, over the words, of
products of a function of the two top ends and a function of the two bottom ends, plus a sum, over the
words, of products of a function of the two left ends and a function of the two right ends. -/
theorem cross_pieces {t : ℕ} (last : Fin t) (x y u v : Fin t → Bool) :
    (if x = v ∧ y = u then (1 : R) else 0) =
      (∑ ω ∈ Words t last, (domCoef last (⅟2 : R) ω * ∏ j, rowTop R (ω j) (x j) (y j)) *
          ∏ j, rowBot R (ω j) (u j) (v j)) +
      ∑ ω ∈ Words t last, (domCoef last (⅟2 : R) ω * ∏ j, colLeft R (ω j) (x j) (u j)) *
          ∏ j, colRight R (ω j) (y j) (v j) := by
  classical
  have h0 : (if x = v ∧ y = u then (1 : R) else 0) =
      ∏ j, (chi R 0 (x j) (u j) * chi R 0 (y j) (v j) - chi R 3 (x j) (y j) * chi R 3 (u j) (v j)) := by
    simp_rw [← cross_one]
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, forall_true_left]
    congr 1
    simp only [funext_iff, forall_and]
  rw [h0, prod_sub_split last]
  congr 1
  · rw [dom_expand last _ _ (fun j l => chi R l.castSucc (x j) (y j) * (⅟2 * chi R l.castSucc (u j) (v j))) (⅟2)
      (fun j => vert_rows (x j) (y j) (u j) (v j))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases h : ω j <;> simp [letterVal, rowTop, rowBot]
  · have h1 : ∀ E : Finset (Fin t),
        (∏ j ∈ E, (-(chi R 3 (x j) (y j) * chi R 3 (u j) (v j)))) *
          ∏ j ∈ Eᶜ, (chi R 0 (x j) (u j) * chi R 0 (y j) (v j)) =
        (∏ j ∈ E, (-(chi R 3 (x j) (y j) * chi R 3 (u j) (v j)))) *
          ∏ j ∈ Eᶜ, (-(-(chi R 0 (x j) (u j) * chi R 0 (y j) (v j)))) := by
      intro E
      simp
    simp_rw [h1]
    rw [dom_expand last (fun j => -(chi R 3 (x j) (y j) * chi R 3 (u j) (v j)))
      (fun j => -(chi R 0 (x j) (u j) * chi R 0 (y j) (v j)))
      (fun j l => colTerm R l (x j) (y j) (u j) (v j)) (⅟2)
      (fun j => horiz_cols (x j) (y j) (u j) (v j))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases h : ω j with _ | l
    · simp [letterVal, colLeft, colRight]
    · fin_cases l <;> simp [letterVal, colLeft, colRight, colTerm]

end bits


/-!
# Networks of wires that hold one bit

A network has a finite type `E` of possible wires, a finite set of active wires, and node functions that read
an assignment of bits to the wires. Its value is the sum, over the assignments that are `false` off the active
set, of the product of the node functions.
-/



open Finset

section cube

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The assignments that are `false` outside `S`. -/
def cube (S : Finset E) : Finset (E → Bool) :=
  Fintype.piFinset (fun e => if e ∈ S then (univ : Finset Bool) else {false})

/-- Restriction of an assignment to `S`. -/
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_2
def res (S : Finset E) (x : E → Bool) : E → Bool := fun e => decide (e ∈ S) && x e

private theorem wm__gh_jkivilin_03198308_2 : True := trivial

theorem mem_cube {S : Finset E} {x : E → Bool} : x ∈ cube S ↔ ∀ e, e ∉ S → x e = false := by
  simp only [cube, Fintype.mem_piFinset]
  constructor
  · intro h e he
    have := h e
    simpa [he] using this
  · intro h e
    by_cases he : e ∈ S
    · simp [he]
    · simp [he, h e he]

theorem res_mem_cube (S : Finset E) (x : E → Bool) : res S x ∈ cube S := by
  rw [mem_cube]
  intro e he
  simp [res, he]

theorem res_of_mem {S : Finset E} {x : E → Bool} (hx : x ∈ cube S) : res S x = x := by
  funext e
  by_cases he : e ∈ S
  · simp [res, he]
  · simp [res, he, mem_cube.1 hx e he]

theorem res_apply_of_mem {S : Finset E} (x : E → Bool) {e : E} (he : e ∈ S) : res S x e = x e := by
  simp [res, he]

theorem res_apply_of_not_mem {S : Finset E} (x : E → Bool) {e : E} (he : e ∉ S) : res S x e = false := by
  simp [res, he]

theorem card_cube (S : Finset E) : (cube S).card = 2 ^ S.card := by
  simp only [cube, Fintype.card_piFinset]
  have : ∀ e : E, (if e ∈ S then (univ : Finset Bool) else {false}).card = if e ∈ S then 2 else 1 := by
    intro e
    split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite]
  simp

variable {M : Type*} [AddCommMonoid M]

/-- A sum over the assignments on a disjoint union is a double sum. -/
theorem cube_split {S T : Finset E} (hd : Disjoint S T) (f : (E → Bool) → M) :
    ∑ x ∈ cube (S ∪ T), f x = ∑ x₁ ∈ cube S, ∑ x₂ ∈ cube T, f (fun e => x₁ e || x₂ e) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (res S x, res T x)) (fun p => fun e => p.1 e || p.2 e) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_product.2 ⟨res_mem_cube S x, res_mem_cube T x⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [mem_cube]
    intro e he
    rw [Finset.mem_union, not_or] at he
    simp [mem_cube.1 h1 e he.1, mem_cube.1 h2 e he.2]
  · intro x hx
    funext e
    by_cases h1 : e ∈ S
    · simp [res, h1]
    · by_cases h2 : e ∈ T
      · simp [res, h1, h2]
      · have : x e = false := mem_cube.1 hx e (by simp [h1, h2])
        simp [res, h1, h2, this]
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    refine Prod.ext ?_ ?_
    · funext e
      by_cases he : e ∈ S
      · have : e ∉ T := Finset.disjoint_left.1 hd he
        simp [res, he, mem_cube.1 h2 e this]
      · simp [res, he, mem_cube.1 h1 e he]
    · funext e
      by_cases he : e ∈ T
      · have : e ∉ S := Finset.disjoint_right.1 hd he
        simp [res, he, mem_cube.1 h1 e this]
      · simp [res, he, mem_cube.1 h2 e he]
  · intro x hx
    congr 1
    funext e
    by_cases h1 : e ∈ S
    · simp [res, h1]
    · by_cases h2 : e ∈ T
      · simp [res, h1, h2]
      · have : x e = false := mem_cube.1 hx e (by simp [h1, h2])
        simp [res, h1, h2, this]

end cube

section prod

variable {E : Type} [Fintype E] [DecidableEq E] {κ : Type} [DecidableEq κ] {R : Type*} [CommRing R]

/-- A product of sums over disjoint sets of wires is one sum over their union. -/
theorem cube_prod (Q : Finset κ) (S : κ → Finset E)
    (hd : ∀ k ∈ Q, ∀ k' ∈ Q, k ≠ k' → Disjoint (S k) (S k')) (T : κ → (E → Bool) → R) :
    ∏ k ∈ Q, ∑ z ∈ cube (S k), T k z = ∑ z ∈ cube (Q.biUnion S), ∏ k ∈ Q, T k (res (S k) z) := by
  induction Q using Finset.induction_on with
  | empty =>
    have : cube (∅ : Finset E) = {fun _ => false} := by
      ext x
      rw [mem_cube, Finset.mem_singleton]
      constructor
      · intro h; funext e; exact h e (by simp)
      · rintro rfl e _; rfl
    simp [this]
  | insert k Q hk ih =>
    have hd' : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (S a) (S b) := fun a ha b hb =>
      hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hdisj : Disjoint (S k) (Q.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd k (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) (fun e => hk (e ▸ hb))
    rw [Finset.prod_insert hk, ih hd', Finset.biUnion_insert, cube_split hdisj, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x₁ h1 => Finset.sum_congr rfl fun x₂ h2 => ?_
    rw [Finset.prod_insert hk]
    congr 1
    · congr 1
      funext e
      by_cases he : e ∈ S k
      · have : e ∉ Q.biUnion S := Finset.disjoint_left.1 hdisj he
        simp [res, he, mem_cube.1 h2 e this]
      · simp [res, he, mem_cube.1 h1 e he]
    · refine Finset.prod_congr rfl fun b hb => ?_
      congr 1
      funext e
      by_cases he : e ∈ S b
      · have h3 : e ∉ S k := fun h =>
          Finset.disjoint_left.1 (hd k (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
            (fun e' => hk (e' ▸ hb))) h he
        simp [res, he, mem_cube.1 h1 e h3]
      · simp [res, he]

end prod

section doubling

variable {E : Type} [Fintype E] [DecidableEq E] {R : Type*} [CommRing R]

/-- A paired wire gets two copies, tied by an equality test. -/
theorem cube_double {A P : Finset E} (hP : P ⊆ A) (f : (E → Bool) → R) :
    ∑ x ∈ cube A, f x =
      ∑ x₁ ∈ cube (A \ P), ∑ yu ∈ cube P, ∑ yl ∈ cube P,
        (if yu = yl then (1 : R) else 0) * f (fun e => x₁ e || yu e) := by
  have hA : A = (A \ P) ∪ P := (Finset.sdiff_union_of_subset hP).symm
  have hd : Disjoint (A \ P) P := Finset.sdiff_disjoint
  conv_lhs => rw [hA]
  rw [cube_split hd]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun yu hyu => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq (cube P) yu]
  simp [hyu]

/-- The equality test on all paired wires is the product of the tests on the gadgets. -/
theorem delta_prod {Γ : Type} [Fintype Γ] {P : Finset E} (Pg : Γ → Finset E)
    (hcover : ∀ e ∈ P, ∃ γ, e ∈ Pg γ) {yu yl : E → Bool} (hu : yu ∈ cube P) (hl : yl ∈ cube P) :
    (if yu = yl then (1 : R) else 0) =
      ∏ γ, (if res (Pg γ) yu = res (Pg γ) yl then (1 : R) else 0) := by
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, forall_true_left]
  congr 1
  apply propext
  constructor
  · rintro rfl γ; rfl
  · intro h
    funext e
    by_cases he : e ∈ P
    · obtain ⟨γ, hγ⟩ := hcover e he
      have := congrFun (h γ) e
      rwa [res_apply_of_mem _ hγ, res_apply_of_mem _ hγ] at this
    · rw [mem_cube.1 hu e he, mem_cube.1 hl e he]

end doubling

section copies

variable {E : Type} [Fintype E] [DecidableEq E] {κ : Type} [DecidableEq κ] {ι : Type} [Fintype ι]
  {R : Type*} [CommRing R]

/-- Wires with three copies: copy 0 is the wire itself, copies 1 and 2 are the upper and the lower end of a
paired wire. -/
def tripleSet (A P : Finset E) : Finset (E × Fin 3) :=
  ((A \ P) ×ˢ ({0} : Finset (Fin 3))) ∪ (P ×ˢ ({1, 2} : Finset (Fin 3)))

/-- What a node of the block `k` reads: the wire itself, the upper copy if `k` is the upper block of the wire,
the lower copy if it is the lower block. -/
def asm (up lo : E → κ) (k : κ) (x : E × Fin 3 → Bool) : E → Bool :=
  fun e => x (e, 0) || (decide (up e = k) && x (e, 1)) || (decide (lo e = k) && x (e, 2))

theorem mem_tripleSet {A P : Finset E} {e : E} {c : Fin 3} :
    (e, c) ∈ tripleSet A P ↔ (e ∈ A ∧ e ∉ P ∧ c = 0) ∨ (e ∈ P ∧ (c = 1 ∨ c = 2)) := by
  simp [tripleSet, and_assoc, eq_comm]

/-- The value of a network, with every paired wire replaced by two copies tied by an equality test. -/
theorem to_copies {A P : Finset E} (hP : P ⊆ A) (up lo : E → κ) (r : ι → κ) (F : ι → (E → Bool) → R)
    (Loc : κ → Finset E)
    (hloc : ∀ s x x', (∀ e ∈ Loc (r s), x e = x' e) → F s x = F s x')
    (hLocP : ∀ k e, e ∈ Loc k → e ∈ P → up e = k ∨ lo e = k) :
    ∑ x ∈ cube A, ∏ s, F s x =
      ∑ x ∈ cube (tripleSet A P),
        (if ∀ e ∈ P, x (e, 1) = x (e, 2) then (1 : R) else 0) * ∏ s, F s (asm up lo (r s) x) := by
  classical
  have hrhs : ∑ x ∈ cube (tripleSet A P),
        (if ∀ e ∈ P, x (e, 1) = x (e, 2) then (1 : R) else 0) * ∏ s, F s (asm up lo (r s) x) =
      ∑ x ∈ (cube (tripleSet A P)).filter (fun x => ∀ e ∈ P, x (e, 1) = x (e, 2)),
        ∏ s, F s (asm up lo (r s) x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hrhs]
  refine Finset.sum_nbij'
    (fun x => fun q : E × Fin 3 => if q.2 = 0 then (decide (q.1 ∉ P) && x q.1) else (decide (q.1 ∈ P) && x q.1))
    (fun y => fun e => y (e, 0) || y (e, 1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rw [mem_cube]
      rintro ⟨e, c⟩ hq
      rw [mem_tripleSet, not_or] at hq
      by_cases hc : c = 0
      · subst hc
        by_cases heP : e ∈ P
        · simp [heP]
        · have heA : e ∉ A := fun h => hq.1 ⟨h, heP, rfl⟩
          simp [heP, mem_cube.1 hx e heA]
      · have heP : e ∉ P := fun h => hq.2 ⟨h, by
          fin_cases c <;> simp_all⟩
        simp [hc, heP]
    · intro e he
      simp
  · intro y hy
    obtain ⟨hy, -⟩ := Finset.mem_filter.1 hy
    rw [mem_cube]
    intro e heA
    have h0 : y (e, 0) = false := mem_cube.1 hy (e, 0) (by
      rw [mem_tripleSet]; rintro (⟨h, -, -⟩ | ⟨h, h' | h'⟩)
      · exact heA h
      · exact absurd h' (by decide)
      · exact absurd h' (by decide))
    have h1 : y (e, 1) = false := mem_cube.1 hy (e, 1) (by
      rw [mem_tripleSet]; rintro (⟨-, -, h'⟩ | ⟨h, -⟩)
      · exact absurd h' (by decide)
      · exact heA (hP h))
    simp [h0, h1]
  · intro x hx
    funext e
    by_cases heP : e ∈ P <;> simp [heP]
  · intro y hy
    obtain ⟨hy, hcons⟩ := Finset.mem_filter.1 hy
    funext ⟨e, c⟩
    by_cases heP : e ∈ P
    · have h0 : y (e, 0) = false := mem_cube.1 hy (e, 0) (by
        rw [mem_tripleSet]; rintro (⟨-, h, -⟩ | ⟨-, h' | h'⟩)
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_3
        · exact h heP
        · exact absurd h' (by decide)
        · exact absurd h' (by decide))
      fin_cases c
      · simp [heP, h0]
      · simp [heP, h0]
      · simp [heP, h0, hcons e heP]
    · have h1 : y (e, 1) = false := mem_cube.1 hy (e, 1) (by
        rw [mem_tripleSet]; rintro (⟨-, -, h'⟩ | ⟨h, -⟩)
        · exact absurd h' (by decide)
        · exact heP h)
      have h2 : y (e, 2) = false := mem_cube.1 hy (e, 2) (by
        rw [mem_tripleSet]; rintro (⟨-, -, h'⟩ | ⟨h, -⟩)
        · exact absurd h' (by decide)
        · exact heP h)
      fin_cases c
      · simp [heP, h1]
      · simp [heP, h1]
      · simp [heP, h2]
  · intro x hx
    refine Finset.prod_congr rfl fun s _ => ?_
    apply hloc
    intro e he
    by_cases heP : e ∈ P
    · rcases hLocP _ e he heP with h | h <;> simp [asm, heP, h]
    · simp [asm, heP]

end copies


/-!
# Cost of ring elements, and networks

A cost model on a commutative ring is a predicate that is closed under sums and products. Networks are sums
over bits on wires of products of node functions; every wire has two end nodes.
-/



open Finset

section cost

/-- A way to measure ring elements: constants cost one, a sum or product costs one more than its parts. -/
structure CostModel (A : Type*) [CommRing A] where
  K : Subring A
  Cost : A → ℕ → Prop
  mono : ∀ {a : A} {s s' : ℕ}, Cost a s → s ≤ s' → Cost a s'
  const : ∀ {a : A}, a ∈ K → Cost a 1
  add : ∀ {a b : A} {s t : ℕ}, Cost a s → Cost b t → Cost (a + b) (s + t + 1)
  mul : ∀ {a b : A} {s t : ℕ}, Cost a s → Cost b t → Cost (a * b) (s + t + 1)

variable {A : Type*} [CommRing A] (cm : CostModel A)

private theorem wm__gh_jkivilin_03198308_3 : True := trivial

theorem CostModel.sum {α : Type*} (s : Finset α) (f : α → A) (t : α → ℕ)
    (h : ∀ i ∈ s, cm.Cost (f i) (t i)) : cm.Cost (∑ i ∈ s, f i) (∑ i ∈ s, (t i + 2) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cm.const (zero_mem cm.K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact cm.mono (cm.add h1 h2) (by omega)

theorem CostModel.prod {α : Type*} (s : Finset α) (f : α → A) (t : α → ℕ)
    (h : ∀ i ∈ s, cm.Cost (f i) (t i)) : cm.Cost (∏ i ∈ s, f i) (∑ i ∈ s, (t i + 2) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cm.const (one_mem cm.K)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact cm.mono (cm.mul h1 h2) (by omega)

theorem nat_sq_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (f i : ℤ))
  exact_mod_cast h

end cost

section cubes

theorem cube_sum {E₁ E₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] {M : Type*}
    [AddCommMonoid M] (S₁ : Finset E₁) (S₂ : Finset E₂) (f : (E₁ ⊕ E₂ → Bool) → M) :
    ∑ x ∈ cube (S₁.disjSum S₂), f x = ∑ x₁ ∈ cube S₁, ∑ x₂ ∈ cube S₂, f (Sum.elim x₁ x₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (fun v => x (Sum.inl v), fun v => x (Sum.inr v)))
    (fun p => Sum.elim p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product, mem_cube, mem_cube]
    exact ⟨fun e he => mem_cube.1 hx _ (by simpa using he), fun e he => mem_cube.1 hx _ (by simpa using he)⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [mem_cube]
    rintro (e | e) he
    · exact mem_cube.1 h1 e (by simpa using he)
    · exact mem_cube.1 h2 e (by simpa using he)
  · intro x _
    funext v
    cases v <;> rfl
  · intro p _
    rfl
  · intro x _
    congr 1
    funext v
    cases v <;> rfl

theorem cube_pi {Γ : Type} [Fintype Γ] [DecidableEq Γ] {D : ℕ} {R : Type*} [CommRing R]
    (I : Γ → Finset (Fin D)) (f : Γ → (Fin D → Bool) → R) :
    ∑ x ∈ cube (univ.filter (fun z : Γ × Fin D => z.2 ∈ I z.1)), ∏ γ, f γ (fun i => x (γ, i)) =
      ∏ γ, ∑ z ∈ cube (I γ), f γ z := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun x γ i => x (γ, i)) (fun z p => z p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset]
    intro γ
    rw [mem_cube]
    intro i hi
    exact mem_cube.1 hx (γ, i) (by simpa using hi)
  · intro z hz
    rw [Fintype.mem_piFinset] at hz
    rw [mem_cube]
    rintro ⟨γ, i⟩ hi
    exact mem_cube.1 (hz γ) i (by simpa using hi)
  · intro x _
    rfl
  · intro z _
    rfl
  · intro x _
    rfl

end cubes

section net

variable {E ι κ : Type} [Fintype E] [DecidableEq E] [DecidableEq ι] [DecidableEq κ] {A : Type*} [CommRing A]

/-- A network: active wires, the two end nodes of every wire, and node functions that read only the wires
at their node. -/
structure Net (E ι : Type) (A : Type*) where
  S : Finset E
  p : E → ι
  q : E → ι
  F : ι → (E → Bool) → A
  ne : ∀ e ∈ S, p e ≠ q e
  loc : ∀ s x x', (∀ e ∈ S, (p e = s ∨ q e = s) → x e = x' e) → F s x = F s x'

/-- The value: the sum over the bits on the active wires of the product of the node functions. -/
def Net.val [Fintype ι] (N : Net E ι A) : A := ∑ x ∈ cube N.S, ∏ s, N.F s x

/-- The wires between two nodes. -/
def Net.W (N : Net E ι A) (s t : ι) : Finset E :=
  N.S.filter (fun e => (N.p e = s ∧ N.q e = t) ∨ (N.p e = t ∧ N.q e = s))

def Net.w (N : Net E ι A) (s t : ι) : ℕ := (N.W s t).card

/-- The sum of the squared weights; the potential is the number of nodes times its square root. -/
def Net.Q [Fintype ι] (N : Net E ι A) : ℕ := ∑ s, ∑ t, N.w s t ^ 2

theorem Net.W_comm (N : Net E ι A) (s t : ι) : N.W s t = N.W t s := by
  ext e
  simp only [Net.W, Finset.mem_filter]
  tauto

theorem Net.w_comm (N : Net E ι A) (s t : ι) : N.w s t = N.w t s := by
  rw [Net.w, Net.w, N.W_comm]

theorem Net.w_self (N : Net E ι A) (s : ι) : N.w s s = 0 := by
  rw [Net.w, Finset.card_eq_zero, Net.W, Finset.filter_eq_empty_iff]
  intro e he h
  rcases h with h | h <;> exact N.ne e he (h.1.trans h.2.symm)

/-- The wires with an end in a set of nodes are at most the sum of the weights at these nodes. -/
theorem Net.ends_le [Fintype ι] (N : Net E ι A) (R : Finset ι) :
    (N.S.filter (fun e => N.p e ∈ R ∨ N.q e ∈ R)).card ≤ ∑ s ∈ R, ∑ t, N.w s t := by
  have hsub : N.S.filter (fun e => N.p e ∈ R ∨ N.q e ∈ R) ⊆
      R.biUnion (fun s => univ.biUnion (fun t => N.W s t)) := by
    intro e he
    obtain ⟨heS, h⟩ := Finset.mem_filter.1 he
    rcases h with h | h
    · exact Finset.mem_biUnion.2 ⟨N.p e, h, Finset.mem_biUnion.2 ⟨N.q e, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨heS, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    · exact Finset.mem_biUnion.2 ⟨N.q e, h, Finset.mem_biUnion.2 ⟨N.p e, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨heS, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
  calc (N.S.filter (fun e => N.p e ∈ R ∨ N.q e ∈ R)).card
      ≤ (R.biUnion fun s => univ.biUnion fun t => N.W s t).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ R, (univ.biUnion fun t => N.W s t).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ R, ∑ t, N.w s t := Finset.sum_le_sum fun s _ => Finset.card_biUnion_le

/-- Inequality (8): the ends at `r` of `M` nodes, squared, are at most `r M` times the sum of squares. -/
theorem Net.ends_sq [Fintype ι] (N : Net E ι A) (R : Finset ι) :
    (N.S.filter (fun e => N.p e ∈ R ∨ N.q e ∈ R)).card ^ 2 ≤ R.card * Fintype.card ι * N.Q := by
  have h1 := N.ends_le R
  have h2 : (∑ s ∈ R, ∑ t, N.w s t) ^ 2 ≤ (R.card * Fintype.card ι) * ∑ s ∈ R, ∑ t, N.w s t ^ 2 := by
    have := nat_sq_sum_le (R ×ˢ (univ : Finset ι)) (fun z => N.w z.1 z.2)
    rw [Finset.card_product, Finset.card_univ, Finset.sum_product, Finset.sum_product] at this
    exact this
  have h3 : ∑ s ∈ R, ∑ t, N.w s t ^ 2 ≤ N.Q :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ R)
  calc (N.S.filter (fun e => N.p e ∈ R ∨ N.q e ∈ R)).card ^ 2
      ≤ (∑ s ∈ R, ∑ t, N.w s t) ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ (R.card * Fintype.card ι) * ∑ s ∈ R, ∑ t, N.w s t ^ 2 := h2
    _ ≤ R.card * Fintype.card ι * N.Q := Nat.mul_le_mul_left _ h3

/-- Merging the nodes of each block into one node. -/
def Net.merge [Fintype ι] (N : Net E ι A) (β : ι → κ) : Net E κ A where
  S := N.S.filter (fun e => β (N.p e) ≠ β (N.q e))
  p := fun e => β (N.p e)
  q := fun e => β (N.q e)
  F := fun k x => ∑ y ∈ cube (N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)),
    ∏ s ∈ univ.filter (fun s => β s = k),
      N.F s (fun e => res (N.S.filter (fun e => β (N.p e) ≠ β (N.q e))) x e || y e)
  ne := fun e he => (Finset.mem_filter.1 he).2
  loc := by
    intro k x x' h
    refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun s hs => ?_
    have hs' : β s = k := (Finset.mem_filter.1 hs).2
    apply N.loc
    intro e he hpq
    by_cases ho : β (N.p e) ≠ β (N.q e)
    · have hm : e ∈ N.S.filter (fun e => β (N.p e) ≠ β (N.q e)) := Finset.mem_filter.2 ⟨he, ho⟩
      have := h e hm (by
        rcases hpq with h1 | h1
        · left; rw [h1, hs']
        · right; rw [h1, hs'])
      simp only [res_apply_of_mem _ hm, this]
    · have hm : e ∉ N.S.filter (fun e => β (N.p e) ≠ β (N.q e)) := fun hm => ho (Finset.mem_filter.1 hm).2
      simp only [res_apply_of_not_mem _ hm]

theorem Net.merge_val [Fintype ι] [Fintype κ] (N : Net E ι A) (β : ι → κ) : (N.merge β).val = N.val := by
  classical
  have hdis : ∀ k ∈ (univ : Finset κ), ∀ k' ∈ (univ : Finset κ), k ≠ k' →
      Disjoint (N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k))
        (N.S.filter (fun e => β (N.p e) = k' ∧ β (N.q e) = k')) := by
    intro k _ k' _ hkk
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hkk ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
  have hdo : Disjoint (N.S.filter (fun e => β (N.p e) ≠ β (N.q e)))
      (univ.biUnion (fun k => N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 h2
    exact (Finset.mem_filter.1 h1).2 ((Finset.mem_filter.1 hk).2.1.trans (Finset.mem_filter.1 hk).2.2.symm)
  have hS : N.S = (N.S.filter (fun e => β (N.p e) ≠ β (N.q e))) ∪
      (univ.biUnion (fun k => N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k))) := by
    ext e
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_4
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro he
      by_cases h : β (N.p e) = β (N.q e)
      · exact Or.inr ⟨β (N.p e), he, rfl, h.symm⟩
      · exact Or.inl ⟨he, h⟩
    · rintro (⟨h, -⟩ | ⟨k, h, -⟩) <;> exact h
  have hval : N.val = ∑ x ∈ cube ((N.S.filter (fun e => β (N.p e) ≠ β (N.q e))) ∪
      (univ.biUnion (fun k => N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)))), ∏ s, N.F s x := by
    rw [← hS]
    rfl
  rw [hval, cube_split hdo]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : ∀ k, (N.merge β).F k x = ∑ y ∈ cube (N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)),
      ∏ s ∈ univ.filter (fun s => β s = k), N.F s (fun e => x e || y e) := by
    intro k
    show ∑ y ∈ cube (N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)),
      ∏ s ∈ univ.filter (fun s => β s = k),
        N.F s (fun e => res (N.S.filter (fun e => β (N.p e) ≠ β (N.q e))) x e || y e) = _
    rw [res_of_mem hx]
  simp_rw [h1]
  rw [cube_prod univ (fun k => N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)) hdis
    (fun k y => ∏ s ∈ univ.filter (fun s => β s = k), N.F s (fun e => x e || y e))]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h2 : ∀ k, ∏ s ∈ univ.filter (fun s => β s = k),
        N.F s (fun e => x e || res (N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)) z e) =
      ∏ s ∈ univ.filter (fun s => β s = k), N.F s (fun e => x e || z e) := by
    intro k
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs' : β s = k := (Finset.mem_filter.1 hs).2
    apply N.loc
    intro e he hpq
    by_cases hi : e ∈ N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)
    · rw [res_apply_of_mem _ hi]
    · rw [res_apply_of_not_mem _ hi]
      have hno : e ∉ univ.biUnion (fun k => N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)) := by
        intro hmem
        obtain ⟨k', -, hk'⟩ := Finset.mem_biUnion.1 hmem
        have hk1 := (Finset.mem_filter.1 hk').2
        apply hi
        have hkk : k' = k := by
          rcases hpq with h | h
          · rw [← hk1.1, h, hs']
          · rw [← hk1.2, h, hs']
        rw [← hkk]
        exact hk'
      rw [mem_cube.1 hz e hno]
  simp_rw [h2]
  exact Finset.prod_fiberwise univ β (fun s => N.F s (fun e => x e || z e))

private theorem wm__gh_jkivilin_03198308_4 : True := trivial

theorem Net.merge_W [Fintype ι] (N : Net E ι A) (β : ι → κ) (k k' : κ) (h : k ≠ k') :
    (N.merge β).W k k' = N.S.filter
      (fun e => (β (N.p e) = k ∧ β (N.q e) = k') ∨ (β (N.p e) = k' ∧ β (N.q e) = k)) := by
  ext e
  have h0 : e ∈ (N.merge β).W k k' ↔ (e ∈ N.S ∧ β (N.p e) ≠ β (N.q e)) ∧
      ((β (N.p e) = k ∧ β (N.q e) = k') ∨ (β (N.p e) = k' ∧ β (N.q e) = k)) := by
    unfold Net.W
    rw [Finset.mem_filter]
    exact and_congr_left' Finset.mem_filter
  rw [h0, Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, -⟩, h2⟩
    exact ⟨he, h2⟩
  · rintro ⟨he, h2⟩
    refine ⟨⟨he, ?_⟩, h2⟩
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h
    · rw [h1, h2]; exact h.symm

theorem Net.merge_cost [Fintype ι] (cm : CostModel A) (N : Net E ι A) (β : ι → κ) (T : ι → ℕ)
    (hT : ∀ s x, cm.Cost (N.F s x) (T s)) (k : κ) (x : E → Bool) :
    cm.Cost ((N.merge β).F k x)
      (2 ^ (N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)).card *
        (∑ s ∈ univ.filter (fun s => β s = k), (T s + 2) + 1 + 2) + 1) := by
  have h := cm.sum (cube (N.S.filter (fun e => β (N.p e) = k ∧ β (N.q e) = k)))
    (fun y => ∏ s ∈ univ.filter (fun s => β s = k),
      N.F s (fun e => res (N.S.filter (fun e => β (N.p e) ≠ β (N.q e))) x e || y e))
    (fun _ => ∑ s ∈ univ.filter (fun s => β s = k), (T s + 2) + 1)
    (fun y _ => cm.prod _ _ _ (fun s _ => hT s _))
  rw [Finset.sum_const, card_cube, smul_eq_mul] at h
  exact h

end net


/-!
# Uncrossing, in general form

A network with gadgets: every gadget has a set of paired wires that run between an upper and a lower block.
The equality tests of these wires are replaced by a sum, over the bits of new wires, of a function `G` of
the upper ends times a function `H` of the lower ends (and, for an expensive gadget, of the upper ends too).
Merging the blocks gives a network on the blocks.
-/



open Finset

section unc

variable {E ι κ Γ : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype Γ] [DecidableEq Γ] {A : Type*} [CommRing A]

structure Gad (E ι κ Γ : Type) (A : Type*) where
  β : ι → κ
  Pg : Γ → Finset E
  gad : E → Γ
  up : Γ → κ
  lo : Γ → κ
  D : ℕ
  I : Γ → Finset (Fin D)
  ex : Γ → Bool
  G : Γ → (Fin D → Bool) → (E → Bool) → A
  H : Γ → (Fin D → Bool) → (E → Bool) → (E → Bool) → A

structure Gad.Ok (g : Gad E ι κ Γ A) (N : Net E ι A) : Prop where
  sub : ∀ γ, g.Pg γ ⊆ N.S
  hgad : ∀ γ, ∀ e ∈ g.Pg γ, g.gad e = γ
  ends : ∀ γ, ∀ e ∈ g.Pg γ, (g.β (N.p e) = g.up γ ∧ g.β (N.q e) = g.lo γ) ∨
    (g.β (N.p e) = g.lo γ ∧ g.β (N.q e) = g.up γ)
  ne : ∀ γ, (g.Pg γ).Nonempty → g.up γ ≠ g.lo γ
  neI : ∀ γ, (g.I γ).Nonempty → g.up γ ≠ g.lo γ

/-- All paired wires. -/
def Gad.P (g : Gad E ι κ Γ A) : Finset E := univ.biUnion g.Pg

def Gad.bitsS (g : Gad E ι κ Γ A) : Finset (Γ × Fin g.D) := univ.filter (fun z => z.2 ∈ g.I z.1)

/-- The wires after uncrossing: three copies of the old wires, and the new wires. -/
def Gad.SS (g : Gad E ι κ Γ A) (N : Net E ι A) : Finset ((E × Fin 3) ⊕ (Γ × Fin g.D)) :=
  (tripleSet N.S g.P).disjSum g.bitsS

/-- The upper ends of the paired wires of a gadget. -/
def Gad.ue (g : Gad E ι κ Γ A) (N : Net E ι A) (γ : Γ) (x : E × Fin 3 → Bool) : E → Bool :=
  fun e => decide (e ∈ g.Pg γ) && (if g.β (N.p e) = g.up γ then x (e, 1) else x (e, 2))

/-- The lower ends of the paired wires of a gadget. -/
def Gad.le (g : Gad E ι κ Γ A) (N : Net E ι A) (γ : Γ) (x : E × Fin 3 → Bool) : E → Bool :=
  fun e => decide (e ∈ g.Pg γ) && (if g.β (N.p e) = g.up γ then x (e, 2) else x (e, 1))

def mask (b : Bool) (u : E → Bool) : E → Bool := fun e => b && u e

def Gad.pp (g : Gad E ι κ Γ A) (N : Net E ι A) : (E × Fin 3) ⊕ (Γ × Fin g.D) → ι ⊕ (Γ × Bool)
  | Sum.inl (e, c) => Sum.inl (if c = 2 then N.q e else N.p e)
  | Sum.inr (γ, _) => Sum.inr (γ, false)

def Gad.qq (g : Gad E ι κ Γ A) (N : Net E ι A) : (E × Fin 3) ⊕ (Γ × Fin g.D) → ι ⊕ (Γ × Bool)
  | Sum.inl (e, c) => if c = 0 then Sum.inl (N.q e) else
      Sum.inr (g.gad e, g.ex (g.gad e) || !(decide (c = 1) == decide (g.β (N.p e) = g.up (g.gad e))))
  | Sum.inr (γ, _) => Sum.inr (γ, true)

def Gad.raw (g : Gad E ι κ Γ A) (N : Net E ι A) :
    ι ⊕ (Γ × Bool) → ((E × Fin 3) ⊕ (Γ × Fin g.D) → Bool) → A
  | Sum.inl s, x => N.F s (asm N.p N.q s (fun v => x (Sum.inl v)))
  | Sum.inr (γ, false), x =>
      g.G γ (fun i => x (Sum.inr (γ, i))) (mask (!g.ex γ) (g.ue N γ (fun v => x (Sum.inl v))))
  | Sum.inr (γ, true), x =>
      g.H γ (fun i => x (Sum.inr (γ, i))) (mask (g.ex γ) (g.ue N γ (fun v => x (Sum.inl v))))
        (g.le N γ (fun v => x (Sum.inl v)))

/-- The network after uncrossing, on the old nodes and two new nodes for every gadget. -/
def Gad.U (g : Gad E ι κ Γ A) (N : Net E ι A) (ok : g.Ok N) :
    Net ((E × Fin 3) ⊕ (Γ × Fin g.D)) (ι ⊕ (Γ × Bool)) A where
  S := g.SS N
  p := g.pp N
  q := g.qq N
  F := fun n x => g.raw N n (res (g.SS N) x)
  ne := by
    rintro (⟨e, c⟩ | ⟨γ, i⟩) hv
    · by_cases hc : c = 0
      · subst hc
        have he : e ∈ N.S := by
          have := (Finset.inl_mem_disjSum).1 hv
          rcases mem_tripleSet.1 this with h | h
          · exact h.1
          · rcases h.2 with h' | h' <;> exact absurd h' (by decide)
        have := N.ne e he
        simp [Gad.pp, Gad.qq, this]
      · simp [Gad.pp, Gad.qq, hc]
    · simp [Gad.pp, Gad.qq]
  loc := by
    intro n x x' h
    have key : ∀ v, (g.pp N v = n ∨ g.qq N v = n) → res (g.SS N) x v = res (g.SS N) x' v := by
      intro v hv
      by_cases hm : v ∈ g.SS N
      · rw [res_apply_of_mem _ hm, res_apply_of_mem _ hm]
        exact h v hm hv
      · rw [res_apply_of_not_mem _ hm, res_apply_of_not_mem _ hm]
    generalize res (g.SS N) x = y at key ⊢
    generalize res (g.SS N) x' = y' at key ⊢
    rcases n with s | ⟨γ, b⟩
    · show N.F s _ = N.F s _
      apply N.loc
      intro e he hpq
      have h0 : y (Sum.inl (e, 0)) = y' (Sum.inl (e, 0)) := key _ (by
        rcases hpq with h1 | h1
        · left; simp [Gad.pp, h1]
        · right; simp [Gad.qq, h1])
      have e1 : (decide (N.p e = s) && y (Sum.inl (e, 1))) = (decide (N.p e = s) && y' (Sum.inl (e, 1))) := by
        by_cases hp : N.p e = s
        · rw [key (Sum.inl (e, 1)) (Or.inl (by simp [Gad.pp, hp]))]
        · simp [hp]
      have e2 : (decide (N.q e = s) && y (Sum.inl (e, 2))) = (decide (N.q e = s) && y' (Sum.inl (e, 2))) := by
        by_cases hq : N.q e = s
        · rw [key (Sum.inl (e, 2)) (Or.inl (by simp [Gad.pp, hq]))]
        · simp [hq]
      show (y (Sum.inl (e, 0)) || (decide (N.p e = s) && y (Sum.inl (e, 1))) ||
          (decide (N.q e = s) && y (Sum.inl (e, 2)))) =
        (y' (Sum.inl (e, 0)) || (decide (N.p e = s) && y' (Sum.inl (e, 1))) ||
          (decide (N.q e = s) && y' (Sum.inl (e, 2))))
      rw [h0, e1, e2]
    · cases b
      · show g.G γ (fun i => y (Sum.inr (γ, i))) (mask (!g.ex γ) (g.ue N γ (fun v => y (Sum.inl v)))) =
          g.G γ (fun i => y' (Sum.inr (γ, i))) (mask (!g.ex γ) (g.ue N γ (fun v => y' (Sum.inl v))))
        have hb : (fun i => y (Sum.inr (γ, i))) = (fun i => y' (Sum.inr (γ, i))) := by
          funext i
          exact key _ (Or.inl rfl)
        have hu : mask (!g.ex γ) (g.ue N γ (fun v => y (Sum.inl v))) =
            mask (!g.ex γ) (g.ue N γ (fun v => y' (Sum.inl v))) := by
          funext e
          by_cases hex : g.ex γ = true
          · simp [mask, hex]
          · by_cases he : e ∈ g.Pg γ
            · have hg := ok.hgad γ e he
              by_cases hb : g.β (N.p e) = g.up γ
              · have := key (Sum.inl (e, 1)) (Or.inr (by simp [Gad.qq, hg, hb, hex]))
                simp [mask, Gad.ue, he, hb, this]
              · have := key (Sum.inl (e, 2)) (Or.inr (by simp [Gad.qq, hg, hb, hex]))
                simp [mask, Gad.ue, he, hb, this]
            · simp [mask, Gad.ue, he]
        rw [hb, hu]
      · show g.H γ (fun i => y (Sum.inr (γ, i))) (mask (g.ex γ) (g.ue N γ (fun v => y (Sum.inl v))))
            (g.le N γ (fun v => y (Sum.inl v))) =
          g.H γ (fun i => y' (Sum.inr (γ, i))) (mask (g.ex γ) (g.ue N γ (fun v => y' (Sum.inl v))))
            (g.le N γ (fun v => y' (Sum.inl v)))
        have hb : (fun i => y (Sum.inr (γ, i))) = (fun i => y' (Sum.inr (γ, i))) := by
          funext i
          exact key _ (Or.inr rfl)
        have hu : mask (g.ex γ) (g.ue N γ (fun v => y (Sum.inl v))) =
            mask (g.ex γ) (g.ue N γ (fun v => y' (Sum.inl v))) := by
          funext e
          by_cases hex : g.ex γ = true
          · by_cases he : e ∈ g.Pg γ
            · have hg := ok.hgad γ e he
              by_cases hb : g.β (N.p e) = g.up γ
              · have := key (Sum.inl (e, 1)) (Or.inr (by simp [Gad.qq, hg, hex]))
                simp [mask, Gad.ue, he, hb, this]
              · have := key (Sum.inl (e, 2)) (Or.inr (by simp [Gad.qq, hg, hex]))
                simp [mask, Gad.ue, he, hb, this]
            · simp [mask, Gad.ue, he]
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_5
          · simp [mask, hex]
        have hl : g.le N γ (fun v => y (Sum.inl v)) = g.le N γ (fun v => y' (Sum.inl v)) := by
          funext e
          by_cases he : e ∈ g.Pg γ
          · have hg := ok.hgad γ e he
            by_cases hb : g.β (N.p e) = g.up γ
            · have := key (Sum.inl (e, 2)) (Or.inr (by simp [Gad.qq, hg, hb]))
              simp [Gad.le, he, hb, this]
            · have := key (Sum.inl (e, 1)) (Or.inr (by simp [Gad.qq, hg, hb]))
              simp [Gad.le, he, hb, this]
          · simp [Gad.le, he]
        rw [hb, hu, hl]

/-- The value after uncrossing, written on the copies of the old wires. -/
def Gad.Zsum (g : Gad E ι κ Γ A) (N : Net E ι A) : A :=
  ∑ x ∈ cube (tripleSet N.S g.P),
    (∏ γ, ∑ z ∈ cube (g.I γ), g.G γ z (mask (!g.ex γ) (g.ue N γ x)) *
        g.H γ z (mask (g.ex γ) (g.ue N γ x)) (g.le N γ x)) *
      ∏ s, N.F s (asm N.p N.q s x)

private theorem wm__gh_jkivilin_03198308_5 : True := trivial

theorem Gad.U_val (g : Gad E ι κ Γ A) (N : Net E ι A) (ok : g.Ok N) : (g.U N ok).val = g.Zsum N := by
  unfold Gad.Zsum
  show ∑ x ∈ cube (g.SS N), ∏ n, g.raw N n (res (g.SS N) x) = _
  have h1 : ∑ x ∈ cube (g.SS N), ∏ n, g.raw N n (res (g.SS N) x) =
      ∑ x ∈ cube (g.SS N), ∏ n, g.raw N n x :=
    Finset.sum_congr rfl fun x hx => by rw [res_of_mem hx]
  rw [h1]
  unfold Gad.SS
  rw [cube_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  have h2 : ∀ x₂ : Γ × Fin g.D → Bool, ∏ n, g.raw N n (Sum.elim x₁ x₂) =
      (∏ s, N.F s (asm N.p N.q s x₁)) *
        ∏ γ, (g.G γ (fun i => x₂ (γ, i)) (mask (!g.ex γ) (g.ue N γ x₁)) *
          g.H γ (fun i => x₂ (γ, i)) (mask (g.ex γ) (g.ue N γ x₁)) (g.le N γ x₁)) := by
    intro x₂
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    refine congrArg₂ (· * ·) rfl ?_
    refine Finset.prod_congr rfl fun γ _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    rfl
  simp_rw [h2]
  rw [← Finset.mul_sum, mul_comm (∏ s, N.F s (asm N.p N.q s x₁))]
  refine congrArg₂ (· * ·) ?_ rfl
  exact cube_pi g.I (fun γ z => g.G γ z (mask (!g.ex γ) (g.ue N γ x₁)) *
    g.H γ z (mask (g.ex γ) (g.ue N γ x₁)) (g.le N γ x₁))

/-- The block of a node after uncrossing. -/
def Gad.bb (g : Gad E ι κ Γ A) : ι ⊕ (Γ × Bool) → κ
  | Sum.inl s => g.β s
  | Sum.inr (γ, b) => if b then g.lo γ else g.up γ

/-- The network on the blocks. -/
def Gad.M (g : Gad E ι κ Γ A) (N : Net E ι A) (ok : g.Ok N) :
    Net ((E × Fin 3) ⊕ (Γ × Fin g.D)) κ A := (g.U N ok).merge g.bb

theorem Gad.M_val (g : Gad E ι κ Γ A) (N : Net E ι A) (ok : g.Ok N) : (g.M N ok).val = g.Zsum N := by
  rw [Gad.M, Net.merge_val, Gad.U_val]

end unc




open Finset

section uncw

variable {E ι κ Γ : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype Γ] [DecidableEq Γ] {A : Type*} [CommRing A]

/-- The wires of the block network between two blocks: unpaired old wires, the new wires of the gadgets
between these blocks, and the upper ends of their paired wires if the gadget is expensive. -/
theorem Gad.M_w (g : Gad E ι κ Γ A) (N : Net E ι A) (ok : g.Ok N) (k k' : κ) (hk : k ≠ k') :
    (g.M N ok).w k k' ≤
      (N.S.filter (fun e => e ∉ g.P ∧
        ((g.β (N.p e) = k ∧ g.β (N.q e) = k') ∨ (g.β (N.p e) = k' ∧ g.β (N.q e) = k)))).card +
      ∑ γ ∈ univ.filter (fun γ => (g.up γ = k ∧ g.lo γ = k') ∨ (g.up γ = k' ∧ g.lo γ = k)),
        ((g.I γ).card + if g.ex γ = true then (g.Pg γ).card else 0) := by
  classical
  unfold Net.w Gad.M
  rw [Net.merge_W _ _ _ _ hk]
  have hsub : (g.U N ok).S.filter (fun v =>
        (g.bb ((g.U N ok).p v) = k ∧ g.bb ((g.U N ok).q v) = k') ∨
        (g.bb ((g.U N ok).p v) = k' ∧ g.bb ((g.U N ok).q v) = k)) ⊆
      ((N.S.filter (fun e => e ∉ g.P ∧
        ((g.β (N.p e) = k ∧ g.β (N.q e) = k') ∨ (g.β (N.p e) = k' ∧ g.β (N.q e) = k)))).image
          (fun e => (Sum.inl (e, 0) : (E × Fin 3) ⊕ (Γ × Fin g.D)))) ∪
      (univ.filter (fun γ => (g.up γ = k ∧ g.lo γ = k') ∨ (g.up γ = k' ∧ g.lo γ = k))).biUnion
        (fun γ => ((g.I γ).image (fun i => (Sum.inr (γ, i) : (E × Fin 3) ⊕ (Γ × Fin g.D)))) ∪
          (if g.ex γ = true then (g.Pg γ).image
            (fun e => (Sum.inl (e, if g.β (N.p e) = g.up γ then 1 else 2) : (E × Fin 3) ⊕ (Γ × Fin g.D)))
          else ∅)) := by
    rintro (⟨e, c⟩ | ⟨γ, i⟩) hv
    · obtain ⟨hS, hb⟩ := Finset.mem_filter.1 hv
      have ht : (e, c) ∈ tripleSet N.S g.P := Finset.inl_mem_disjSum.1 hS
      rcases mem_tripleSet.1 ht with ⟨heS, heP, rfl⟩ | ⟨heP, hc⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨heS, heP, ?_⟩, rfl⟩)
        simpa [Gad.U, Gad.pp, Gad.qq, Gad.bb] using hb
      · obtain ⟨γ, -, heγ⟩ := Finset.mem_biUnion.1 heP
        have hg := ok.hgad γ e heγ
        have hne := ok.ne γ ⟨e, heγ⟩
        have hne' : ¬ g.lo γ = g.up γ := fun h => hne h.symm
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, ?_⟩)
        rcases hc with rfl | rfl <;> rcases ok.ends γ e heγ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          cases hex : g.ex γ <;>
          simp [Gad.U, Gad.pp, Gad.qq, Gad.bb, hg, h1, h2, hex, hne, hne'] at hb ⊢ <;>
          first
            | exact ⟨hb, heγ⟩
            | (rcases hb with ⟨a, b⟩ | ⟨a, b⟩ <;> first | exact absurd (a.symm.trans b) hk | exact absurd (b.symm.trans a) hk)
    · obtain ⟨hS, hb⟩ := Finset.mem_filter.1 hv
      have hi : i ∈ g.I γ := by
        have := Finset.inr_mem_disjSum.1 hS
        simpa [Gad.bitsS] using this
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, hi, rfl⟩)⟩)
      simpa [Gad.U, Gad.pp, Gad.qq, Gad.bb] using hb
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  refine Nat.add_le_add Finset.card_image_le (le_trans Finset.card_biUnion_le ?_)
  refine Finset.sum_le_sum fun γ _ => le_trans (Finset.card_union_le _ _) ?_
  refine Nat.add_le_add Finset.card_image_le ?_
  split_ifs
  · exact Finset.card_image_le
  · simp

/-- The wires inside a block of the block network are at most the old wires with an end in the block. -/
theorem Gad.M_inner (g : Gad E ι κ Γ A) (N : Net E ι A) (ok : g.Ok N) (k : κ) :
    ((g.U N ok).S.filter (fun v => g.bb ((g.U N ok).p v) = k ∧ g.bb ((g.U N ok).q v) = k)).card ≤
      (N.S.filter (fun e => g.β (N.p e) = k ∨ g.β (N.q e) = k)).card := by
  classical
  rw [← Finset.card_map ⟨(some : E → Option E), Option.some_injective _⟩]
  refine Finset.card_le_card_of_injOn
    (fun v => Sum.elim (fun z : E × Fin 3 => some z.1) (fun _ => none) v) ?_ ?_
  · rintro (⟨e, c⟩ | ⟨γ, i⟩) hv
    · obtain ⟨hS, hb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      have ht : (e, c) ∈ tripleSet N.S g.P := Finset.inl_mem_disjSum.1 hS
      have heS : e ∈ N.S := by
        rcases mem_tripleSet.1 ht with h | h
        · exact h.1
        · obtain ⟨γ, -, heγ⟩ := Finset.mem_biUnion.1 h.1
          exact ok.sub γ heγ
      refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨e, Finset.mem_filter.2 ⟨heS, ?_⟩, rfl⟩)
      have h1 := hb.1
      by_cases hc : c = 2
      · right; simpa [Gad.U, Gad.pp, Gad.bb, hc] using h1
      · left; simpa [Gad.U, Gad.pp, Gad.bb, hc] using h1
    · exfalso
      obtain ⟨hS, hb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      have hi : i ∈ g.I γ := by
        have := Finset.inr_mem_disjSum.1 hS
        simpa [Gad.bitsS] using this
      have h1 : g.up γ = k := by simpa [Gad.U, Gad.pp, Gad.bb] using hb.1
      have h2 : g.lo γ = k := by simpa [Gad.U, Gad.qq, Gad.bb] using hb.2
      exact ok.neI γ ⟨i, hi⟩ (h1.trans h2.symm)
  · rintro (⟨e, c⟩ | ⟨γ, i⟩) hv (⟨e', c'⟩ | ⟨γ', i'⟩) hv' heq
    · obtain ⟨hS, hb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      obtain ⟨hS', hb'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv')
      have hee : e = e' := by simpa using heq
      subst hee
      have ht : (e, c) ∈ tripleSet N.S g.P := Finset.inl_mem_disjSum.1 hS
      have ht' : (e, c') ∈ tripleSet N.S g.P := Finset.inl_mem_disjSum.1 hS'
      have hcc : c = c' := by
        rcases mem_tripleSet.1 ht with ⟨-, heP, hc⟩ | ⟨heP, hc⟩
        · rcases mem_tripleSet.1 ht' with ⟨-, -, hc'⟩ | ⟨heP', -⟩
          · rw [hc, hc']
          · exact absurd heP' heP
        · rcases mem_tripleSet.1 ht' with ⟨-, heP', -⟩ | ⟨-, hc'⟩
          · exact absurd heP heP'
          · obtain ⟨γ, -, heγ⟩ := Finset.mem_biUnion.1 heP
            have hne := ok.ne γ ⟨e, heγ⟩
            have h1 := hb.1
            have h1' := hb'.1
            by_contra hcc
            have hpq : g.β (N.p e) = k ∧ g.β (N.q e) = k := by
              rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
                first
                  | exact absurd rfl hcc
                  | (constructor <;> first
                      | simpa [Gad.U, Gad.pp, Gad.bb] using h1
                      | simpa [Gad.U, Gad.pp, Gad.bb] using h1')
            rcases ok.ends γ e heγ with ⟨a, b⟩ | ⟨a, b⟩
            · exact hne (a.symm.trans (hpq.1.trans (hpq.2.symm.trans b)))
            · exact hne (b.symm.trans (hpq.2.trans (hpq.1.symm.trans a)))
      rw [hcc]
    · simp at heq
    · simp at heq
    · exfalso
      obtain ⟨hS, hb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      have hi : i ∈ g.I γ := by
        have := Finset.inr_mem_disjSum.1 hS
        simpa [Gad.bitsS] using this
      have h1 : g.up γ = k := by simpa [Gad.U, Gad.pp, Gad.bb] using hb.1
      have h2 : g.lo γ = k := by simpa [Gad.U, Gad.qq, Gad.bb] using hb.2
      exact ok.neI γ ⟨i, hi⟩ (h1.trans h2.symm)

/-- The cost of a node function of the block network. -/
theorem Gad.M_cost (cm : CostModel A) (g : Gad E ι κ Γ A) (N : Net E ι A) (ok : g.Ok N) (T : ℕ)
    (hT : ∀ s x, cm.Cost (N.F s x) T) (hG : ∀ γ z u, g.G γ z u ∈ cm.K)
    (hH : ∀ γ z u l, g.H γ z u l ∈ cm.K) (k : κ) (x : (E × Fin 3) ⊕ (Γ × Fin g.D) → Bool) :
    cm.Cost ((g.M N ok).F k x)
      (2 ^ (N.S.filter (fun e => g.β (N.p e) = k ∨ g.β (N.q e) = k)).card *
        (Fintype.card ι * (T + 2) + 6 * Fintype.card Γ + 3) + 1) := by
  have hc : ∀ n y, cm.Cost ((g.U N ok).F n y)
      (Sum.elim (fun _ : ι => T) (fun _ : Γ × Bool => 1) n) := by
    rintro (s | ⟨γ, b⟩) y
    · exact hT s _
    · cases b
      · exact cm.const (hG _ _ _)
      · exact cm.const (hH _ _ _ _)
  have h := Net.merge_cost cm (g.U N ok) g.bb _ hc k x
  refine cm.mono h ?_
  have h1 := g.M_inner N ok k
  have h2 : ∑ n ∈ univ.filter (fun n => g.bb n = k),
      (Sum.elim (fun _ : ι => T) (fun _ : Γ × Bool => 1) n + 2) ≤
      Fintype.card ι * (T + 2) + 6 * Fintype.card Γ := by
    refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (le_of_eq ?_)
    rw [Fintype.sum_sum_type]
    simp [Fintype.card_prod]
    ring
  have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h1
  have h4 := Nat.mul_le_mul h3 (show ∑ n ∈ univ.filter (fun n => g.bb n = k),
      (Sum.elim (fun _ : ι => T) (fun _ : Γ × Bool => 1) n + 2) + 1 + 2 ≤
      Fintype.card ι * (T + 2) + 6 * Fintype.card Γ + 3 by omega)
  exact Nat.succ_le_succ h4

end uncw


/-!
# The two pieces of a rectangle, for any number of pairs, and their index in bits
-/



open Finset

section pieces

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The words of the row piece; for no pairs, the one empty word. -/
def WR (t : ℕ) : Finset (Fin t → Letter) := if h : 0 < t then Words t ⟨t - 1, by omega⟩ else univ

/-- The words of the column piece; for no pairs, none. -/
def WC (t : ℕ) : Finset (Fin t → Letter) := if h : 0 < t then Words t ⟨t - 1, by omega⟩ else ∅

def cf (R : Type*) [CommRing R] [Invertible (2 : R)] (t : ℕ) (ω : Fin t → Letter) : R :=
  if h : 0 < t then domCoef ⟨t - 1, by omega⟩ (⅟2 : R) ω else 1

def aR (R : Type*) [CommRing R] [Invertible (2 : R)] (t : ℕ) (ω : Fin t → Letter) (X Y : Fin t → Bool) : R :=
  cf R t ω * ∏ j, rowTop R (ω j) (X j) (Y j)
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_6

private theorem wm__gh_jkivilin_03198308_6 : True := trivial

def bR (R : Type*) [CommRing R] [Invertible (2 : R)] (t : ℕ) (ω : Fin t → Letter) (U V : Fin t → Bool) : R :=
  ∏ j, rowBot R (ω j) (U j) (V j)

def aC (R : Type*) [CommRing R] [Invertible (2 : R)] (t : ℕ) (ω : Fin t → Letter) (X U : Fin t → Bool) : R :=
  cf R t ω * ∏ j, colLeft R (ω j) (X j) (U j)

def bC (R : Type*) [CommRing R] [Invertible (2 : R)] (t : ℕ) (ω : Fin t → Letter) (Y V : Fin t → Bool) : R :=
  ∏ j, colRight R (ω j) (Y j) (V j)

/-- The row piece: products of a function of the top ends and a function of the bottom ends. -/
def rowP (R : Type*) [CommRing R] [Invertible (2 : R)] (t : ℕ) (X Y U V : Fin t → Bool) : R :=
  ∑ ω ∈ WR t, aR R t ω X Y * bR R t ω U V

/-- The column piece: products of a function of the left ends and a function of the right ends. -/
def colP (R : Type*) [CommRing R] [Invertible (2 : R)] (t : ℕ) (X Y U V : Fin t → Bool) : R :=
  ∑ ω ∈ WC t, aC R t ω X U * bC R t ω Y V

theorem pieces_sum (t : ℕ) (X Y U V : Fin t → Bool) :
    (if X = V ∧ Y = U then (1 : R) else 0) = rowP R t X Y U V + colP R t X Y U V := by
  by_cases h : 0 < t
  · have := cross_pieces (R := R) ⟨t - 1, by omega⟩ X Y U V
    rw [this]
    simp only [rowP, colP, WR, WC, aR, bR, aC, bC, cf, dif_pos h]
  · obtain rfl : t = 0 := by omega
    have h1 : X = V := Subsingleton.elim _ _
    have h2 : Y = U := Subsingleton.elim _ _
    simp [rowP, colP, WR, WC, aR, bR, cf, h1, h2]

theorem card_WR (t : ℕ) : (WR t).card ≤ 2 ^ dbits t := by
  by_cases h : 0 < t
  · simp only [WR, dif_pos h]
    exact card_Words_le _
  · obtain rfl : t = 0 := by omega
    simp [WR, dbits]

theorem card_WC (t : ℕ) : (WC t).card ≤ 2 ^ dbits t := by
  by_cases h : 0 < t
  · simp only [WC, dif_pos h]
    exact card_Words_le _
  · simp [WC, h]

theorem dbits_le_two (t : ℕ) : dbits t ≤ 2 * t := by
  unfold dbits
  omega

section consts

variable (K : Subring R) (hK : ⅟2 ∈ K)
include hK

omit [Invertible (2 : R)] hK in
theorem chi_mem (c : Fin 4) (p q : Bool) : chi R c p q ∈ K := by
  fin_cases c <;> cases p <;> cases q <;> simp [chi]

omit [Invertible (2 : R)] hK in
theorem rowTop_mem (o : Letter) (p q : Bool) : rowTop R o p q ∈ K := by
  rcases o with _ | l <;> simp only [rowTop] <;> exact chi_mem K _ _ _

theorem rowBot_mem (o : Letter) (p q : Bool) : rowBot R o p q ∈ K := by
  rcases o with _ | l <;> simp only [rowBot]
  · exact chi_mem K _ _ _
  · exact K.mul_mem hK (chi_mem K _ _ _)

omit [Invertible (2 : R)] hK in
theorem colLeft_mem (o : Letter) (p q : Bool) : colLeft R o p q ∈ K := by
  rcases o with _ | l
  · simp only [colLeft]; exact chi_mem K _ _ _
  · match l with
    | 0 => simp only [colLeft]; exact chi_mem K _ _ _
    | 1 => simp only [colLeft]; exact chi_mem K _ _ _
    | 2 => simp only [colLeft]; exact chi_mem K _ _ _

theorem colRight_mem (o : Letter) (p q : Bool) : colRight R o p q ∈ K := by
  rcases o with _ | l
  · simp only [colRight]; exact K.neg_mem (chi_mem K _ _ _)
  · match l with
    | 0 => simp only [colRight]; exact K.mul_mem hK (chi_mem K _ _ _)
    | 1 => simp only [colRight]; exact K.mul_mem hK (chi_mem K _ _ _)
    | 2 => simp only [colRight]; exact K.mul_mem (K.neg_mem hK) (chi_mem K _ _ _)

theorem cf_mem (t : ℕ) (ω : Fin t → Letter) : cf R t ω ∈ K := by
  unfold cf
  split_ifs
  · unfold domCoef
    refine K.sum_mem fun D _ => K.prod_mem fun j _ => ?_
    rcases ω j with _ | l <;> simp only [letterCoef] <;> split_ifs <;>
      first | exact K.one_mem | exact K.zero_mem | exact hK | exact K.neg_mem K.one_mem
  · exact K.one_mem

theorem aR_mem (t : ℕ) (ω : Fin t → Letter) (X Y : Fin t → Bool) : aR R t ω X Y ∈ K :=
  K.mul_mem (cf_mem K hK t ω) (K.prod_mem fun _ _ => rowTop_mem K _ _ _)

theorem bR_mem (t : ℕ) (ω : Fin t → Letter) (U V : Fin t → Bool) : bR R t ω U V ∈ K :=
  K.prod_mem fun _ _ => rowBot_mem K hK _ _ _

theorem aC_mem (t : ℕ) (ω : Fin t → Letter) (X U : Fin t → Bool) : aC R t ω X U ∈ K :=
  K.mul_mem (cf_mem K hK t ω) (K.prod_mem fun _ _ => colLeft_mem K _ _ _)

theorem bC_mem (t : ℕ) (ω : Fin t → Letter) (Y V : Fin t → Bool) : bC R t ω Y V ∈ K :=
  K.prod_mem fun _ _ => colRight_mem K hK _ _ _

theorem rowP_mem (t : ℕ) (X Y U V : Fin t → Bool) : rowP R t X Y U V ∈ K :=
  K.sum_mem fun _ _ => K.mul_mem (aR_mem K hK _ _ _ _) (bR_mem K hK _ _ _ _)

theorem colP_mem (t : ℕ) (X Y U V : Fin t → Bool) : colP R t X Y U V ∈ K :=
  K.sum_mem fun _ _ => K.mul_mem (aC_mem K hK _ _ _ _) (bC_mem K hK _ _ _ _)

end consts

end pieces

section decode

variable {Ω : Type} [DecidableEq Ω] {D : ℕ}

/-- The first `d` of `D` bit positions. -/
def lowBits (D d : ℕ) : Finset (Fin D) := univ.filter (fun i => i.val < d)

theorem card_lowBits {d : ℕ} (hd : d ≤ D) : (lowBits D d).card = d := by
  have h : lowBits D d = (Finset.univ : Finset (Fin d)).map (Fin.castLEEmb hd) := by
    ext i
    simp only [lowBits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem lowBits_zero : lowBits D 0 = ∅ := by
  simp [lowBits]

theorem exists_dec (W : Finset Ω) (L : Finset (Fin D)) (hW : W.card ≤ 2 ^ L.card) :
    ∃ dec : (Fin D → Bool) → Option Ω, ∃ enc : Ω → (Fin D → Bool),
      Set.InjOn enc W ∧ (∀ ω ∈ W, enc ω ∈ cube L ∧ dec (enc ω) = some ω) ∧
      (∀ z, z ∉ W.image enc → dec z = none) := by
  classical
  have hc : Fintype.card W ≤ Fintype.card (cube L) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_cube]
    exact hW
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  let enc : Ω → (Fin D → Bool) := fun ω => if h : ω ∈ W then (emb ⟨ω, h⟩).1 else fun _ => false
  have hinj : Set.InjOn enc W := by
    intro a ha b hb hab
    simp only [enc, dif_pos (Finset.mem_coe.1 ha), dif_pos (Finset.mem_coe.1 hb)] at hab
    have := emb.injective (Subtype.ext hab)
    exact congrArg Subtype.val this
  refine ⟨fun z => if h : ∃ ω ∈ W, enc ω = z then some (Classical.choose h) else none, enc, hinj, ?_, ?_⟩
  · intro ω hω
    refine ⟨?_, ?_⟩
    · simp only [enc, dif_pos hω]
      exact (emb ⟨ω, hω⟩).2
    · have h : ∃ ω' ∈ W, enc ω' = enc ω := ⟨ω, hω, rfl⟩
      beta_reduce
      rw [dif_pos h]
      have hs := Classical.choose_spec h
      exact congrArg some (hinj (Finset.mem_coe.2 hs.1) (Finset.mem_coe.2 hω) hs.2)
  · intro z hz
    have h : ¬ ∃ ω ∈ W, enc ω = z := by
      rintro ⟨ω, hω, rfl⟩
      exact hz (Finset.mem_image_of_mem _ hω)
    beta_reduce
    rw [dif_neg h]

/-- A decoding of the bit strings on `L` into the elements of `W`. -/
noncomputable def decW (W : Finset Ω) (L : Finset (Fin D)) : (Fin D → Bool) → Option Ω :=
  if h : W.card ≤ 2 ^ L.card then Classical.choose (exists_dec W L h) else fun _ => none

/-- A sum of products over `W` is a sum over the bit strings. -/
theorem dec_sum {R : Type*} [CommRing R] (W : Finset Ω) (L : Finset (Fin D)) (hW : W.card ≤ 2 ^ L.card)
    (a b : Ω → R) :
    ∑ z ∈ cube L, (decW W L z).elim 0 a * (decW W L z).elim 0 b = ∑ ω ∈ W, a ω * b ω := by
  classical
  unfold decW
  rw [dif_pos hW]
  obtain ⟨enc, hinj, h1, h2⟩ := Classical.choose_spec (exists_dec W L hW)
  generalize Classical.choose (exists_dec W L hW) = dec at h1 h2
  have hsub : W.image enc ⊆ cube L := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hz
    exact (h1 ω hω).1
  rw [← Finset.sum_subset hsub (fun z _ hz => by rw [h2 z hz]; simp), Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(h1 ω hω).2]
  rfl

end decode


/-!
# The grid: rectangles, paired wires, and the gadgets for rows and for columns
-/



open Finset

section grid

/-- A rectangle: rows `a`, `a'` and columns `b`, `b'`; it is used when `a < a'` and `b < b'`. -/
abbrev Rc (K : ℕ) := Fin K × Fin K × Fin K × Fin K

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  {K : ℕ}

theorem exists_enum (W : Finset E) (t : ℕ) (h : t ≤ W.card) :
    ∃ f : Fin t → E, Function.Injective f ∧ ∀ j, f j ∈ W := by
  refine ⟨fun j => (W.equivFin.symm (Fin.castLE h j)).1, ?_, fun j => (W.equivFin.symm (Fin.castLE h j)).2⟩
  intro i j hij
  have := W.equivFin.symm.injective (Subtype.ext hij)
  exact Fin.castLE_injective h this

/-- The wires on the first diagonal of a rectangle, and on the second. -/
def gD1 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : Finset E :=
  N.W (g (γ.1, γ.2.2.1)) (g (γ.2.1, γ.2.2.2))

def gD2 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : Finset E :=
  N.W (g (γ.1, γ.2.2.2)) (g (γ.2.1, γ.2.2.1))

/-- The number of pairs of a rectangle. -/
def gtt (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : ℕ :=
  if γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2 then min (gD1 N g γ).card (gD2 N g γ).card else 0

theorem gtt_le1 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : gtt N g γ ≤ (gD1 N g γ).card := by
  unfold gtt
  split_ifs
  · exact min_le_left _ _
  · exact Nat.zero_le _

theorem gtt_le2 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : gtt N g γ ≤ (gD2 N g γ).card := by
  unfold gtt
  split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

theorem gtt_pos {N : Net E ι A} {g : Fin K × Fin K ≃ ι} {γ : Rc K} (h : 0 < gtt N g γ) :
    γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2 := by
  unfold gtt at h
  split_ifs at h with h1
  · exact h1
  · omega

/-- The paired wires of the two diagonals. -/
noncomputable def ge1 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : Fin (gtt N g γ) → E :=
  Classical.choose (exists_enum (gD1 N g γ) (gtt N g γ) (gtt_le1 N g γ))

noncomputable def ge2 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : Fin (gtt N g γ) → E :=
  Classical.choose (exists_enum (gD2 N g γ) (gtt N g γ) (gtt_le2 N g γ))

-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_7
private theorem wm__gh_jkivilin_03198308_7 : True := trivial

theorem ge1_inj (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : Function.Injective (ge1 N g γ) :=
  (Classical.choose_spec (exists_enum (gD1 N g γ) (gtt N g γ) (gtt_le1 N g γ))).1

theorem ge1_mem (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (j : Fin (gtt N g γ)) :
    ge1 N g γ j ∈ gD1 N g γ :=
  (Classical.choose_spec (exists_enum (gD1 N g γ) (gtt N g γ) (gtt_le1 N g γ))).2 j

theorem ge2_inj (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : Function.Injective (ge2 N g γ) :=
  (Classical.choose_spec (exists_enum (gD2 N g γ) (gtt N g γ) (gtt_le2 N g γ))).1

theorem ge2_mem (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (j : Fin (gtt N g γ)) :
    ge2 N g γ j ∈ gD2 N g γ :=
  (Classical.choose_spec (exists_enum (gD2 N g γ) (gtt N g γ) (gtt_le2 N g γ))).2 j

noncomputable def gPg (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : Finset E :=
  univ.image (ge1 N g γ) ∪ univ.image (ge2 N g γ)

/-- The rectangle of a wire: the rows and the columns of its two ends, in order. -/
def ggad (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (e : E) : Rc K :=
  (min (g.symm (N.p e)).1 (g.symm (N.q e)).1, max (g.symm (N.p e)).1 (g.symm (N.q e)).1,
    min (g.symm (N.p e)).2 (g.symm (N.q e)).2, max (g.symm (N.p e)).2 (g.symm (N.q e)).2)

/-- The number of bit positions for new wires. -/
def gDD (N : Net E ι A) : ℕ := 2 * N.S.card + 1

theorem mem_gD1 {N : Net E ι A} {g : Fin K × Fin K ≃ ι} {γ : Rc K} {e : E} :
    e ∈ gD1 N g γ ↔ e ∈ N.S ∧ ((N.p e = g (γ.1, γ.2.2.1) ∧ N.q e = g (γ.2.1, γ.2.2.2)) ∨
      (N.p e = g (γ.2.1, γ.2.2.2) ∧ N.q e = g (γ.1, γ.2.2.1))) := by
  unfold gD1 Net.W
  rw [Finset.mem_filter]

theorem mem_gD2 {N : Net E ι A} {g : Fin K × Fin K ≃ ι} {γ : Rc K} {e : E} :
    e ∈ gD2 N g γ ↔ e ∈ N.S ∧ ((N.p e = g (γ.1, γ.2.2.2) ∧ N.q e = g (γ.2.1, γ.2.2.1)) ∨
      (N.p e = g (γ.2.1, γ.2.2.1) ∧ N.q e = g (γ.1, γ.2.2.2))) := by
  unfold gD2 Net.W
  rw [Finset.mem_filter]

theorem mem_gPg {N : Net E ι A} {g : Fin K × Fin K ≃ ι} {γ : Rc K} {e : E} :
    e ∈ gPg N g γ ↔ (∃ j, ge1 N g γ j = e) ∨ (∃ j, ge2 N g γ j = e) := by
  simp [gPg]

/-- A paired wire of a rectangle: the rectangle is used, and the wire joins the ends of a diagonal. -/
theorem pg_cases {N : Net E ι A} {g : Fin K × Fin K ≃ ι} {γ : Rc K} {e : E} (h : e ∈ gPg N g γ) :
    γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2 ∧ e ∈ N.S ∧
    ((g.symm (N.p e) = (γ.1, γ.2.2.1) ∧ g.symm (N.q e) = (γ.2.1, γ.2.2.2)) ∨
     (g.symm (N.p e) = (γ.2.1, γ.2.2.2) ∧ g.symm (N.q e) = (γ.1, γ.2.2.1)) ∨
     (g.symm (N.p e) = (γ.1, γ.2.2.2) ∧ g.symm (N.q e) = (γ.2.1, γ.2.2.1)) ∨
     (g.symm (N.p e) = (γ.2.1, γ.2.2.1) ∧ g.symm (N.q e) = (γ.1, γ.2.2.2))) := by
  rcases mem_gPg.1 h with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨h1, h2⟩ := gtt_pos (Fin.pos j)
    obtain ⟨hS, hc⟩ := mem_gD1.1 (ge1_mem N g γ j)
    refine ⟨h1, h2, hS, ?_⟩
    rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact Or.inl ⟨by rw [hp, Equiv.symm_apply_apply], by rw [hq, Equiv.symm_apply_apply]⟩
    · exact Or.inr (Or.inl ⟨by rw [hp, Equiv.symm_apply_apply], by rw [hq, Equiv.symm_apply_apply]⟩)
  · obtain ⟨h1, h2⟩ := gtt_pos (Fin.pos j)
    obtain ⟨hS, hc⟩ := mem_gD2.1 (ge2_mem N g γ j)
    refine ⟨h1, h2, hS, ?_⟩
    rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hp, Equiv.symm_apply_apply], by rw [hq, Equiv.symm_apply_apply]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [hp, Equiv.symm_apply_apply], by rw [hq, Equiv.symm_apply_apply]⟩))

theorem ggad_eq {N : Net E ι A} {g : Fin K × Fin K ≃ ι} {γ : Rc K} {e : E} (h : e ∈ gPg N g γ) :
    ggad N g e = γ := by
  obtain ⟨h1, h2, -, hc⟩ := pg_cases h
  obtain ⟨a, a', b, b'⟩ := γ
  simp only at h1 h2 hc
  unfold ggad
  rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    simp [hp, hq, min_eq_left h1.le, max_eq_right h1.le, min_eq_right h1.le, max_eq_left h1.le,
      min_eq_left h2.le, max_eq_right h2.le, min_eq_right h2.le, max_eq_left h2.le]

/-- Reading the paired wires of the two diagonals off a set of ends. -/
noncomputable def gf1 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (u : E → Bool) :
    Fin (gtt N g γ) → Bool := fun j => u (ge1 N g γ j)

noncomputable def gf2 (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (u : E → Bool) :
    Fin (gtt N g γ) → Bool := fun j => u (ge2 N g γ j)

variable [Invertible (2 : A)]

/-- The gadgets for merging rows: the row piece is cheap, the column piece is expensive. -/
noncomputable def gadRow (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) :
    Gad E ι (Fin K) (Rc K) A where
  β := fun s => (g.symm s).1
  Pg := gPg N g
  gad := ggad N g
  up := fun γ => γ.1
  lo := fun γ => γ.2.1
  D := gDD N
  I := fun γ => if π γ = true then ∅ else lowBits (gDD N) (dbits (gtt N g γ))
  ex := π
  G := fun γ z u => if π γ = true then 1 else
    (decW (WR (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z).elim 0
      (fun ω => aR A (gtt N g γ) ω (gf1 N g γ u) (gf2 N g γ u))
  H := fun γ z u l => if π γ = true then
      colP A (gtt N g γ) (gf1 N g γ u) (gf2 N g γ u) (gf2 N g γ l) (gf1 N g γ l)
    else (decW (WR (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z).elim 0
      (fun ω => bR A (gtt N g γ) ω (gf2 N g γ l) (gf1 N g γ l))

/-- The gadgets for merging columns: the column piece is cheap, the row piece is expensive. -/
noncomputable def gadCol (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) :
    Gad E ι (Fin K) (Rc K) A where
  β := fun s => (g.symm s).2
  Pg := gPg N g
  gad := ggad N g
  up := fun γ => γ.2.2.1
  lo := fun γ => γ.2.2.2
  D := gDD N
  I := fun γ => if π γ = true then lowBits (gDD N) (dbits (gtt N g γ)) else ∅
  ex := fun γ => !π γ
  G := fun γ z u => if π γ = true then
      (decW (WC (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z).elim 0
        (fun ω => aC A (gtt N g γ) ω (gf1 N g γ u) (gf2 N g γ u))
    else 1
  H := fun γ z u l => if π γ = true then
      (decW (WC (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z).elim 0
        (fun ω => bC A (gtt N g γ) ω (gf2 N g γ l) (gf1 N g γ l))
    else rowP A (gtt N g γ) (gf1 N g γ u) (gf2 N g γ l) (gf2 N g γ u) (gf1 N g γ l)

theorem lowBits_pos {D d : ℕ} (h : (lowBits D d).Nonempty) : 0 < d := by
  obtain ⟨i, hi⟩ := h
  have := (Finset.mem_filter.1 hi).2
  omega

theorem dbits_pos {t : ℕ} (h : 0 < dbits t) : 0 < t := by
  unfold dbits at h
  omega

theorem gadRow_ok (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) : (gadRow N g π).Ok N where
  sub := fun γ e he => (pg_cases he).2.2.1
  hgad := fun γ e he => ggad_eq he
  ends := by
    intro γ e he
    obtain ⟨-, -, -, hc⟩ := pg_cases he
    show ((g.symm (N.p e)).1 = γ.1 ∧ (g.symm (N.q e)).1 = γ.2.1) ∨
      ((g.symm (N.p e)).1 = γ.2.1 ∧ (g.symm (N.q e)).1 = γ.1)
    rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> simp [hp, hq]
  ne := by
    rintro γ ⟨e, he⟩
    exact ne_of_lt (pg_cases he).1
  neI := by
    intro γ hI
    show γ.1 ≠ γ.2.1
    have hI' : (if π γ = true then (∅ : Finset (Fin (gDD N))) else lowBits (gDD N) (dbits (gtt N g γ))).Nonempty := hI
    split_ifs at hI' with h
    · simp at hI'
    · exact ne_of_lt (gtt_pos (dbits_pos (lowBits_pos hI'))).1

theorem gadCol_ok (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) : (gadCol N g π).Ok N where
  sub := fun γ e he => (pg_cases he).2.2.1
  hgad := fun γ e he => ggad_eq he
  ends := by
    intro γ e he
    obtain ⟨-, -, -, hc⟩ := pg_cases he
    show ((g.symm (N.p e)).2 = γ.2.2.1 ∧ (g.symm (N.q e)).2 = γ.2.2.2) ∨
      ((g.symm (N.p e)).2 = γ.2.2.2 ∧ (g.symm (N.q e)).2 = γ.2.2.1)
    rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> simp [hp, hq]
  ne := by
    rintro γ ⟨e, he⟩
    exact ne_of_lt (pg_cases he).2.1
  neI := by
    intro γ hI
    show γ.2.2.1 ≠ γ.2.2.2
    have hI' : (if π γ = true then lowBits (gDD N) (dbits (gtt N g γ)) else (∅ : Finset (Fin (gDD N)))).Nonempty := hI
    split_ifs at hI' with h
    · exact ne_of_lt (gtt_pos (dbits_pos (lowBits_pos hI'))).2
    · simp at hI'

end grid




open Finset

section gridval

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  {K : ℕ}

theorem cube_empty {E' : Type} [Fintype E'] [DecidableEq E'] : cube (∅ : Finset E') = {fun _ => false} := by
  ext x
  rw [mem_cube, Finset.mem_singleton]
  constructor
  · intro h; funext e; exact h e (by simp)
  · rintro rfl e _; rfl

theorem mask_true (u : E → Bool) : mask true u = u := by
  funext e; simp [mask]

/-- The end of a wire at a node, among the two copies. -/
def endAt (N : Net E ι A) (s : ι) (e : E) (x : E × Fin 3 → Bool) : Bool :=
  if N.p e = s then x (e, 1) else x (e, 2)

/-- The four ends of the pairs of a rectangle: top left, bottom right, top right, bottom left. -/
noncomputable def gX (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (x : E × Fin 3 → Bool) :
    Fin (gtt N g γ) → Bool := fun j => endAt N (g (γ.1, γ.2.2.1)) (ge1 N g γ j) x

noncomputable def gV (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (x : E × Fin 3 → Bool) :
    Fin (gtt N g γ) → Bool := fun j => endAt N (g (γ.2.1, γ.2.2.2)) (ge1 N g γ j) x

noncomputable def gY (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (x : E × Fin 3 → Bool) :
    Fin (gtt N g γ) → Bool := fun j => endAt N (g (γ.1, γ.2.2.2)) (ge2 N g γ j) x

noncomputable def gU (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (x : E × Fin 3 → Bool) :
    Fin (gtt N g γ) → Bool := fun j => endAt N (g (γ.2.1, γ.2.2.1)) (ge2 N g γ j) x

/-- All paired wires. -/
noncomputable def gP (N : Net E ι A) (g : Fin K × Fin K ≃ ι) : Finset E := univ.biUnion (gPg N g)

variable [Invertible (2 : A)]

/-- The piece of a rectangle under a choice. -/
noncomputable def gpc (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (γ : Rc K)
    (x : E × Fin 3 → Bool) : A :=
  if π γ = true then colP A (gtt N g γ) (gX N g γ x) (gY N g γ x) (gU N g γ x) (gV N g γ x)
  else rowP A (gtt N g γ) (gX N g γ x) (gY N g γ x) (gU N g γ x) (gV N g γ x)

/-- The value of the network with the equality tests of the paired wires replaced by the chosen pieces. -/
noncomputable def Zg (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) : A :=
  ∑ x ∈ cube (tripleSet N.S (gP N g)), (∏ γ, gpc N g π γ x) * ∏ s, N.F s (asm N.p N.q s x)

theorem ge1_pg (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (j : Fin (gtt N g γ)) :
    ge1 N g γ j ∈ gPg N g γ := mem_gPg.2 (Or.inl ⟨j, rfl⟩)

theorem ge2_pg (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (j : Fin (gtt N g γ)) :
    ge2 N g γ j ∈ gPg N g γ := mem_gPg.2 (Or.inr ⟨j, rfl⟩)

/-- The two ends of a wire of the first diagonal, by rows and by columns. -/
theorem d1_ends (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (j : Fin (gtt N g γ))
    (x : E × Fin 3 → Bool) :
    (gX N g γ x j = if (g.symm (N.p (ge1 N g γ j))).1 = γ.1 then x (ge1 N g γ j, 1) else x (ge1 N g γ j, 2)) ∧
    (gV N g γ x j = if (g.symm (N.p (ge1 N g γ j))).1 = γ.1 then x (ge1 N g γ j, 2) else x (ge1 N g γ j, 1)) ∧
    (gX N g γ x j = if (g.symm (N.p (ge1 N g γ j))).2 = γ.2.2.1 then x (ge1 N g γ j, 1)
      else x (ge1 N g γ j, 2)) ∧
    (gV N g γ x j = if (g.symm (N.p (ge1 N g γ j))).2 = γ.2.2.1 then x (ge1 N g γ j, 2)
      else x (ge1 N g γ j, 1)) := by
  obtain ⟨h1, h2⟩ := gtt_pos (Fin.pos j)
  obtain ⟨-, hc⟩ := mem_gD1.1 (ge1_mem N g γ j)
  have n1 : γ.2.1 ≠ γ.1 := ne_of_gt h1
  have n2 : γ.2.2.2 ≠ γ.2.2.1 := ne_of_gt h2
  rcases hc with ⟨hp, -⟩ | ⟨hp, -⟩ <;> simp [gX, gV, endAt, hp, n1, n2, Ne.symm n1, Ne.symm n2]

/-- The two ends of a wire of the second diagonal, by rows and by columns. -/
theorem d2_ends (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) (j : Fin (gtt N g γ))
    (x : E × Fin 3 → Bool) :
    (gY N g γ x j = if (g.symm (N.p (ge2 N g γ j))).1 = γ.1 then x (ge2 N g γ j, 1) else x (ge2 N g γ j, 2)) ∧
    (gU N g γ x j = if (g.symm (N.p (ge2 N g γ j))).1 = γ.1 then x (ge2 N g γ j, 2) else x (ge2 N g γ j, 1)) ∧
    (gU N g γ x j = if (g.symm (N.p (ge2 N g γ j))).2 = γ.2.2.1 then x (ge2 N g γ j, 1)
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_8
      else x (ge2 N g γ j, 2)) ∧
    (gY N g γ x j = if (g.symm (N.p (ge2 N g γ j))).2 = γ.2.2.1 then x (ge2 N g γ j, 2)
      else x (ge2 N g γ j, 1)) := by
  obtain ⟨h1, h2⟩ := gtt_pos (Fin.pos j)
  obtain ⟨-, hc⟩ := mem_gD2.1 (ge2_mem N g γ j)
  have n1 : γ.2.1 ≠ γ.1 := ne_of_gt h1
  have n2 : γ.2.2.2 ≠ γ.2.2.1 := ne_of_gt h2
  rcases hc with ⟨hp, -⟩ | ⟨hp, -⟩ <;> simp [gY, gU, endAt, hp, n1, n2, Ne.symm n1, Ne.symm n2]

private theorem wm__gh_jkivilin_03198308_8 : True := trivial

theorem dbits_le_DD (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) : dbits (gtt N g γ) ≤ gDD N := by
  have h1 := dbits_le_two (gtt N g γ)
  have h2 := gtt_le1 N g γ
  have h3 : (gD1 N g γ).card ≤ N.S.card := Finset.card_le_card (Finset.filter_subset _ _)
  unfold gDD
  omega

theorem rows_Z (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) :
    (gadRow N g π).Zsum N = Zg N g π := by
  unfold Gad.Zsum Zg
  refine Finset.sum_congr rfl fun x _ => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun γ _ => ?_) rfl
  have e1 : gf1 N g γ ((gadRow N g π).ue N γ x) = gX N g γ x := by
    funext j
    show (decide (ge1 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge1 N g γ j))).1 = γ.1 then x (ge1 N g γ j, 1) else x (ge1 N g γ j, 2))) = _
    rw [(d1_ends N g γ j x).1, decide_eq_true (ge1_pg N g γ j), Bool.true_and]
  have e2 : gf2 N g γ ((gadRow N g π).ue N γ x) = gY N g γ x := by
    funext j
    show (decide (ge2 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge2 N g γ j))).1 = γ.1 then x (ge2 N g γ j, 1) else x (ge2 N g γ j, 2))) = _
    rw [(d2_ends N g γ j x).1, decide_eq_true (ge2_pg N g γ j), Bool.true_and]
  have e3 : gf2 N g γ ((gadRow N g π).le N γ x) = gU N g γ x := by
    funext j
    show (decide (ge2 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge2 N g γ j))).1 = γ.1 then x (ge2 N g γ j, 2) else x (ge2 N g γ j, 1))) = _
    rw [(d2_ends N g γ j x).2.1, decide_eq_true (ge2_pg N g γ j), Bool.true_and]
  have e4 : gf1 N g γ ((gadRow N g π).le N γ x) = gV N g γ x := by
    funext j
    show (decide (ge1 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge1 N g γ j))).1 = γ.1 then x (ge1 N g γ j, 2) else x (ge1 N g γ j, 1))) = _
    rw [(d1_ends N g γ j x).2.1, decide_eq_true (ge1_pg N g γ j), Bool.true_and]
  by_cases hπ : π γ = true
  · have hI : (gadRow N g π).I γ = ∅ := by
      show (if π γ = true then (∅ : Finset (Fin (gDD N))) else _) = _
      rw [if_pos hπ]
      rfl
    have hex : (gadRow N g π).ex γ = true := hπ
    rw [hI, cube_empty, Finset.sum_singleton, hex, mask_true]
    show (if π γ = true then (1 : A) else _) * (if π γ = true then _ else _) = _
    rw [if_pos hπ, if_pos hπ, one_mul, e1, e2, e3, e4]
    unfold gpc
    rw [if_pos hπ]
  · have hI : (gadRow N g π).I γ = lowBits (gDD N) (dbits (gtt N g γ)) := by
      show (if π γ = true then (∅ : Finset (Fin (gDD N))) else _) = _
      rw [if_neg hπ]
    have hex : (gadRow N g π).ex γ = false := Bool.eq_false_of_not_eq_true hπ
    rw [hI, hex]
    show ∑ z ∈ cube (lowBits (gDD N) (dbits (gtt N g γ))),
      (if π γ = true then (1 : A) else _) * (if π γ = true then _ else _) = _
    simp only [if_neg hπ, Bool.not_false, mask_true, e1, e2, e3, e4]
    rw [dec_sum (WR (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ)))
      (by rw [card_lowBits (dbits_le_DD N g γ)]; exact card_WR _)]
    unfold gpc
    rw [if_neg hπ]
    rfl

theorem cols_Z (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) :
    (gadCol N g π).Zsum N = Zg N g π := by
  unfold Gad.Zsum Zg
  refine Finset.sum_congr rfl fun x _ => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun γ _ => ?_) rfl
  have e1 : gf1 N g γ ((gadCol N g π).ue N γ x) = gX N g γ x := by
    funext j
    show (decide (ge1 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge1 N g γ j))).2 = γ.2.2.1 then x (ge1 N g γ j, 1) else x (ge1 N g γ j, 2))) = _
    rw [(d1_ends N g γ j x).2.2.1, decide_eq_true (ge1_pg N g γ j), Bool.true_and]
  have e2 : gf2 N g γ ((gadCol N g π).ue N γ x) = gU N g γ x := by
    funext j
    show (decide (ge2 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge2 N g γ j))).2 = γ.2.2.1 then x (ge2 N g γ j, 1) else x (ge2 N g γ j, 2))) = _
    rw [(d2_ends N g γ j x).2.2.1, decide_eq_true (ge2_pg N g γ j), Bool.true_and]
  have e3 : gf2 N g γ ((gadCol N g π).le N γ x) = gY N g γ x := by
    funext j
    show (decide (ge2 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge2 N g γ j))).2 = γ.2.2.1 then x (ge2 N g γ j, 2) else x (ge2 N g γ j, 1))) = _
    rw [(d2_ends N g γ j x).2.2.2, decide_eq_true (ge2_pg N g γ j), Bool.true_and]
  have e4 : gf1 N g γ ((gadCol N g π).le N γ x) = gV N g γ x := by
    funext j
    show (decide (ge1 N g γ j ∈ gPg N g γ) && (if (g.symm (N.p (ge1 N g γ j))).2 = γ.2.2.1 then x (ge1 N g γ j, 2) else x (ge1 N g γ j, 1))) = _
    rw [(d1_ends N g γ j x).2.2.2, decide_eq_true (ge1_pg N g γ j), Bool.true_and]
  by_cases hπ : π γ = true
  · have hI : (gadCol N g π).I γ = lowBits (gDD N) (dbits (gtt N g γ)) := by
      show (if π γ = true then _ else (∅ : Finset (Fin (gDD N)))) = _
      rw [if_pos hπ]
    have hex : (gadCol N g π).ex γ = false := by
      show (!π γ) = false
      rw [hπ]; rfl
    rw [hI, hex]
    show ∑ z ∈ cube (lowBits (gDD N) (dbits (gtt N g γ))),
      (if π γ = true then _ else (1 : A)) * (if π γ = true then _ else _) = _
    simp only [if_pos hπ, Bool.not_false, mask_true, e1, e2, e3, e4]
    rw [dec_sum (WC (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ)))
      (by rw [card_lowBits (dbits_le_DD N g γ)]; exact card_WC _)]
    unfold gpc
    rw [if_pos hπ]
    rfl
  · have hI : (gadCol N g π).I γ = ∅ := by
      show (if π γ = true then _ else (∅ : Finset (Fin (gDD N)))) = _
      rw [if_neg hπ]
      rfl
    have hex : (gadCol N g π).ex γ = true := by
      show (!π γ) = true
      rw [Bool.eq_false_of_not_eq_true hπ]; rfl
    rw [hI, cube_empty, Finset.sum_singleton, hex, mask_true]
    show (if π γ = true then _ else (1 : A)) * (if π γ = true then _ else _) = _
    rw [if_neg hπ, if_neg hπ, one_mul, e1, e2, e3, e4]
    unfold gpc
    rw [if_neg hπ]

end gridval




open Finset

section expand

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  {K : ℕ} [Invertible (2 : A)]

theorem gP_sub (N : Net E ι A) (g : Fin K × Fin K ≃ ι) : gP N g ⊆ N.S := by
  intro e he
  obtain ⟨γ, -, h⟩ := Finset.mem_biUnion.1 he
  exact (pg_cases h).2.2.1

/-- The equality tests of all paired wires, rectangle by rectangle. -/
theorem delta_grid (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (x : E × Fin 3 → Bool) :
    (if ∀ e ∈ gP N g, x (e, 1) = x (e, 2) then (1 : A) else 0) =
      ∏ γ, (if gX N g γ x = gV N g γ x ∧ gY N g γ x = gU N g γ x then (1 : A) else 0) := by
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, forall_true_left]
  congr 1
  apply propext
  constructor
  · intro h γ
    constructor
    · funext j
      have := h (ge1 N g γ j) (Finset.mem_biUnion.2 ⟨γ, Finset.mem_univ _, ge1_pg N g γ j⟩)
      show endAt N _ (ge1 N g γ j) x = endAt N _ (ge1 N g γ j) x
      unfold endAt
      rw [this]
      split_ifs <;> rfl
    · funext j
      have := h (ge2 N g γ j) (Finset.mem_biUnion.2 ⟨γ, Finset.mem_univ _, ge2_pg N g γ j⟩)
      show endAt N _ (ge2 N g γ j) x = endAt N _ (ge2 N g γ j) x
      unfold endAt
      rw [this]
      split_ifs <;> rfl
  · intro h e he
    obtain ⟨γ, -, hγ⟩ := Finset.mem_biUnion.1 he
    rcases mem_gPg.1 hγ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h1 := congrFun (h γ).1 j
      rw [(d1_ends N g γ j x).1, (d1_ends N g γ j x).2.1] at h1
      split_ifs at h1
      · exact h1
      · exact h1.symm
    · have h1 := congrFun (h γ).2 j
      rw [(d2_ends N g γ j x).1, (d2_ends N g γ j x).2.1] at h1
      split_ifs at h1
      · exact h1
      · exact h1.symm

/-- **One level, the expansion.** The value is the sum over the choices of the values with the chosen
pieces. -/
theorem grid_expand (N : Net E ι A) (g : Fin K × Fin K ≃ ι) : N.val = ∑ π : Rc K → Bool, Zg N g π := by
  have h1 := to_copies (gP_sub N g) N.p N.q (id : ι → ι) N.F
    (fun k => N.S.filter (fun e => N.p e = k ∨ N.q e = k))
    (fun s x x' h => N.loc s x x' (fun e he hpq => h e (Finset.mem_filter.2 ⟨he, hpq⟩)))
    (fun k e he _ => (Finset.mem_filter.1 he).2)
  unfold Net.val
  rw [h1]
  unfold Zg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [delta_grid, ← Finset.sum_mul]
  refine congrArg₂ (· * ·) ?_ rfl
  have h2 : ∀ γ, (if gX N g γ x = gV N g γ x ∧ gY N g γ x = gU N g γ x then (1 : A) else 0) =
      ∑ c : Bool, (if c = true then colP A (gtt N g γ) (gX N g γ x) (gY N g γ x) (gU N g γ x) (gV N g γ x)
        else rowP A (gtt N g γ) (gX N g γ x) (gY N g γ x) (gU N g γ x) (gV N g γ x)) := by
    intro γ
    rw [pieces_sum, Fintype.sum_bool, if_pos rfl, if_neg (by decide), add_comm]
  simp_rw [h2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

end expand




open Finset

section weights

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  {K : ℕ} [Invertible (2 : A)]

theorem card_d1_sdiff (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) :
    ((gD1 N g γ) \ gP N g).card ≤ (gD1 N g γ).card - gtt N g γ := by
  have himg : univ.image (ge1 N g γ) ⊆ gD1 N g γ := by
    intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    exact ge1_mem N g γ j
  have hsub : (gD1 N g γ) \ gP N g ⊆ (gD1 N g γ) \ univ.image (ge1 N g γ) := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
    refine Finset.mem_sdiff.2 ⟨h1, fun h3 => h2 ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h3
    exact Finset.mem_biUnion.2 ⟨γ, Finset.mem_univ _, ge1_pg N g γ j⟩
  have hc := Finset.card_sdiff_add_card_eq_card himg
  have hi : (univ.image (ge1 N g γ)).card = gtt N g γ := by
    rw [Finset.card_image_of_injective _ (ge1_inj N g γ), Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_card hsub
  omega

theorem card_d2_sdiff (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) :
    ((gD2 N g γ) \ gP N g).card ≤ (gD2 N g γ).card - gtt N g γ := by
  have himg : univ.image (ge2 N g γ) ⊆ gD2 N g γ := by
    intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    exact ge2_mem N g γ j
  have hsub : (gD2 N g γ) \ gP N g ⊆ (gD2 N g γ) \ univ.image (ge2 N g γ) := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
    refine Finset.mem_sdiff.2 ⟨h1, fun h3 => h2 ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h3
    exact Finset.mem_biUnion.2 ⟨γ, Finset.mem_univ _, ge2_pg N g γ j⟩
  have hc := Finset.card_sdiff_add_card_eq_card himg
  have hi : (univ.image (ge2 N g γ)).card = gtt N g γ := by
    rw [Finset.card_image_of_injective _ (ge2_inj N g γ), Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_card hsub
  omega

theorem card_pg_le (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (γ : Rc K) :
    (gPg N g γ).card ≤ 2 * gtt N g γ := by
  unfold gPg
  have h1 : (univ.image (ge1 N g γ)).card ≤ gtt N g γ := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have h2 : (univ.image (ge2 N g γ)).card ≤ gtt N g γ := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have := Finset.card_union_le (univ.image (ge1 N g γ)) (univ.image (ge2 N g γ))
  omega

/-- The unpaired wires and the new wires of a rectangle, in the row network and in the column network. -/
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_9
def gfR (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (γ : Rc K) : ℕ :=
  ((gD1 N g γ).card - gtt N g γ) + ((gD2 N g γ).card - gtt N g γ) +
    (if π γ = true then 2 * gtt N g γ else dbits (gtt N g γ))

private theorem wm__gh_jkivilin_03198308_9 : True := trivial

def gfC (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (γ : Rc K) : ℕ :=
  ((gD1 N g γ).card - gtt N g γ) + ((gD2 N g γ).card - gtt N g γ) +
    (if π γ = true then dbits (gtt N g γ) else 2 * gtt N g γ)

theorem gtt_invalid {N : Net E ι A} {g : Fin K × Fin K ≃ ι} {γ : Rc K}
    (h : ¬ (γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2)) : gtt N g γ = 0 := by
  unfold gtt
  rw [if_neg h]

theorem dbits_zero : dbits 0 = 0 := by
  unfold dbits
  omega

/-- The unpaired wires between two rows. -/
theorem row_unpaired (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (a a' : Fin K) :
    (N.S.filter (fun e => e ∉ gP N g ∧ (((g.symm (N.p e)).1 = a ∧ (g.symm (N.q e)).1 = a') ∨
      ((g.symm (N.p e)).1 = a' ∧ (g.symm (N.q e)).1 = a)))).card ≤
    ∑ b, N.w (g (a, b)) (g (a', b)) +
      ∑ b, ∑ b', (if b < b' then ((gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) +
        ((gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) else 0) := by
  classical
  have hsub : N.S.filter (fun e => e ∉ gP N g ∧ (((g.symm (N.p e)).1 = a ∧ (g.symm (N.q e)).1 = a') ∨
      ((g.symm (N.p e)).1 = a' ∧ (g.symm (N.q e)).1 = a))) ⊆
      univ.biUnion (fun b => univ.biUnion (fun b' => N.W (g (a, b)) (g (a', b')) \ gP N g)) := by
    intro e he
    obtain ⟨heS, heP, hc⟩ := Finset.mem_filter.1 he
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Finset.mem_biUnion.2 ⟨(g.symm (N.p e)).2, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨(g.symm (N.q e)).2, Finset.mem_univ _, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨heS, Or.inl ⟨?_, ?_⟩⟩, heP⟩⟩⟩
      · have : g.symm (N.p e) = (a, (g.symm (N.p e)).2) := Prod.ext h1 rfl
        rw [← this, Equiv.apply_symm_apply]
      · have : g.symm (N.q e) = (a', (g.symm (N.q e)).2) := Prod.ext h2 rfl
        rw [← this, Equiv.apply_symm_apply]
    · refine Finset.mem_biUnion.2 ⟨(g.symm (N.q e)).2, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨(g.symm (N.p e)).2, Finset.mem_univ _, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨heS, Or.inr ⟨?_, ?_⟩⟩, heP⟩⟩⟩
      · have : g.symm (N.p e) = (a', (g.symm (N.p e)).2) := Prod.ext h1 rfl
        rw [← this, Equiv.apply_symm_apply]
      · have : g.symm (N.q e) = (a, (g.symm (N.q e)).2) := Prod.ext h2 rfl
        rw [← this, Equiv.apply_symm_apply]
  have hterm : ∀ b b' : Fin K, (N.W (g (a, b)) (g (a', b')) \ gP N g).card ≤
      (if b = b' then N.w (g (a, b)) (g (a', b)) else 0) +
      (if b < b' then (gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b') else 0) +
      (if b' < b then (gD2 N g (a, a', b', b)).card - gtt N g (a, a', b', b) else 0) := by
    intro b b'
    rcases lt_trichotomy b b' with hlt | rfl | hgt
    · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (not_lt_of_gt hlt), zero_add, add_zero]
      exact card_d1_sdiff N g (a, a', b, b')
    · rw [if_pos rfl, if_neg (lt_irrefl _), if_neg (lt_irrefl _), add_zero, add_zero]
      exact Finset.card_le_card Finset.sdiff_subset
    · rw [if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), if_pos hgt, add_zero, zero_add]
      exact card_d2_sdiff N g (a, a', b', b)
  have h1 : (univ.biUnion (fun b => univ.biUnion (fun b' => N.W (g (a, b)) (g (a', b')) \ gP N g))).card ≤
      ∑ b, ∑ b', (N.W (g (a, b)) (g (a', b')) \ gP N g).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun b _ => Finset.card_biUnion_le)
  have h2 := Finset.sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin K))) =>
    Finset.sum_le_sum (fun b' (_ : b' ∈ (univ : Finset (Fin K))) => hterm b b'))
  have h3 : ∑ b : Fin K, ∑ b' : Fin K, (if b' < b then (gD2 N g (a, a', b', b)).card - gtt N g (a, a', b', b)
      else 0) = ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then (gD2 N g (a, a', b, b')).card -
        gtt N g (a, a', b, b') else 0) := Finset.sum_comm
  have h4 : ∑ b : Fin K, ∑ b' : Fin K, (if b = b' then N.w (g (a, b)) (g (a', b)) else 0) =
      ∑ b, N.w (g (a, b)) (g (a', b)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h5 : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then ((gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) +
        ((gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) else 0) =
      ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then (gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b') else 0) +
      ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then (gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b') else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    split_ifs <;> simp
  simp only [Finset.sum_add_distrib] at h2
  rw [h3, h4] at h2
  rw [h5]
  have := Finset.card_le_card hsub
  omega

end weights




open Finset

section weights2

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  {K : ℕ} [Invertible (2 : A)]

theorem cR_zero {N : Net E ι A} {g : Fin K × Fin K ≃ ι} (π : Rc K → Bool) {γ : Rc K}
    (h : ¬ (γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2)) (c : Bool) :
    (if c = true then 2 * gtt N g γ else dbits (gtt N g γ)) = 0 := by
  rw [gtt_invalid h, dbits_zero]
  split_ifs <;> rfl

/-- The new wires, and the kept ends of the expensive rectangles, between two rows. -/
theorem row_bits (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (a a' : Fin K) (h : a < a') :
    ∑ γ ∈ univ.filter (fun γ : Rc K => (γ.1 = a ∧ γ.2.1 = a') ∨ (γ.1 = a' ∧ γ.2.1 = a)),
      (((gadRow N g π).I γ).card + if (gadRow N g π).ex γ = true then ((gadRow N g π).Pg γ).card else 0) ≤
    ∑ b, ∑ b', (if b < b' then (if π (a, a', b, b') = true then 2 * gtt N g (a, a', b, b')
      else dbits (gtt N g (a, a', b, b'))) else 0) := by
  classical
  have hbit : ∀ γ : Rc K, (((gadRow N g π).I γ).card +
      if (gadRow N g π).ex γ = true then ((gadRow N g π).Pg γ).card else 0) ≤
      (if π γ = true then 2 * gtt N g γ else dbits (gtt N g γ)) := by
    intro γ
    show ((if π γ = true then (∅ : Finset (Fin (gDD N))) else lowBits (gDD N) (dbits (gtt N g γ))).card +
      if π γ = true then (gPg N g γ).card else 0) ≤ _
    by_cases hπ : π γ = true
    · rw [if_pos hπ, if_pos hπ, if_pos hπ, Finset.card_empty, zero_add]
      exact card_pg_le N g γ
    · rw [if_neg hπ, if_neg hπ, if_neg hπ, card_lowBits (dbits_le_DD N g γ), add_zero]
  rw [Finset.sum_filter]
  have hle : ∀ γ : Rc K, (if (γ.1 = a ∧ γ.2.1 = a') ∨ (γ.1 = a' ∧ γ.2.1 = a) then
      (((gadRow N g π).I γ).card + if (gadRow N g π).ex γ = true then ((gadRow N g π).Pg γ).card else 0)
      else 0) ≤
      (if γ.1 = a ∧ γ.2.1 = a' ∧ γ.2.2.1 < γ.2.2.2 then
        (if π γ = true then 2 * gtt N g γ else dbits (gtt N g γ)) else 0) := by
    intro γ
    by_cases hm : (γ.1 = a ∧ γ.2.1 = a') ∨ (γ.1 = a' ∧ γ.2.1 = a)
    · rw [if_pos hm]
      by_cases hv : γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2
      · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos (show γ.1 = a ∧ γ.2.1 = a' ∧ γ.2.2.1 < γ.2.2.2 from ⟨h1, h2, hv.2⟩)]
          exact hbit γ
        · have := hv.1
          rw [h1, h2] at this
          exact absurd this (not_lt_of_gt h)
      · refine le_trans (hbit γ) ?_
        rw [cR_zero π hv (π γ)]
        exact Nat.zero_le _
    · rw [if_neg hm]
      exact Nat.zero_le _
  refine le_trans (Finset.sum_le_sum fun γ _ => hle γ) (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun a0 _ hne => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a0' _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => if_neg (fun h => hne h.1))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a' (fun a0' _ hne => by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => if_neg (fun h => hne h.2.1))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  by_cases hb : b < b'
  · rw [if_pos ⟨rfl, rfl, hb⟩, if_pos hb]
  · rw [if_neg (fun h => hb h.2.2), if_neg hb]

/-- **The weights of the row network.** -/
theorem row_w (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (a a' : Fin K) (h : a < a') :
    ((gadRow N g π).M N (gadRow_ok N g π)).w a a' ≤
      ∑ b, N.w (g (a, b)) (g (a', b)) + ∑ b, ∑ b', (if b < b' then gfR N g π (a, a', b, b') else 0) := by
  have hM := (gadRow N g π).M_w N (gadRow_ok N g π) a a' (ne_of_lt h)
  have h1 := row_unpaired N g a a'
  have h2 := row_bits N g π a a' h
  have h3 : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then gfR N g π (a, a', b, b') else 0) =
      ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then ((gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) +
        ((gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) else 0) +
      ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then (if π (a, a', b, b') = true then 2 * gtt N g (a, a', b, b')
        else dbits (gtt N g (a, a', b, b'))) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hb : b < b'
    · rw [if_pos hb, if_pos hb, if_pos hb]
      rfl
    · rw [if_neg hb, if_neg hb, if_neg hb]
  rw [h3, ← add_assoc]
  exact le_trans hM (Nat.add_le_add h1 h2)

/-- The unpaired wires between two columns. -/
theorem col_unpaired (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (b b' : Fin K) :
    (N.S.filter (fun e => e ∉ gP N g ∧ (((g.symm (N.p e)).2 = b ∧ (g.symm (N.q e)).2 = b') ∨
      ((g.symm (N.p e)).2 = b' ∧ (g.symm (N.q e)).2 = b)))).card ≤
    ∑ a, N.w (g (a, b)) (g (a, b')) +
      ∑ a, ∑ a', (if a < a' then ((gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) +
        ((gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) else 0) := by
  classical
  have hsub : N.S.filter (fun e => e ∉ gP N g ∧ (((g.symm (N.p e)).2 = b ∧ (g.symm (N.q e)).2 = b') ∨
      ((g.symm (N.p e)).2 = b' ∧ (g.symm (N.q e)).2 = b))) ⊆
      univ.biUnion (fun a => univ.biUnion (fun a' => N.W (g (a, b)) (g (a', b')) \ gP N g)) := by
    intro e he
    obtain ⟨heS, heP, hc⟩ := Finset.mem_filter.1 he
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Finset.mem_biUnion.2 ⟨(g.symm (N.p e)).1, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨(g.symm (N.q e)).1, Finset.mem_univ _, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨heS, Or.inl ⟨?_, ?_⟩⟩, heP⟩⟩⟩
      · have : g.symm (N.p e) = ((g.symm (N.p e)).1, b) := Prod.ext rfl h1
        rw [← this, Equiv.apply_symm_apply]
      · have : g.symm (N.q e) = ((g.symm (N.q e)).1, b') := Prod.ext rfl h2
        rw [← this, Equiv.apply_symm_apply]
    · refine Finset.mem_biUnion.2 ⟨(g.symm (N.q e)).1, Finset.mem_univ _, Finset.mem_biUnion.2
        ⟨(g.symm (N.p e)).1, Finset.mem_univ _, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨heS, Or.inr ⟨?_, ?_⟩⟩, heP⟩⟩⟩
      · have : g.symm (N.p e) = ((g.symm (N.p e)).1, b') := Prod.ext rfl h1
        rw [← this, Equiv.apply_symm_apply]
      · have : g.symm (N.q e) = ((g.symm (N.q e)).1, b) := Prod.ext rfl h2
        rw [← this, Equiv.apply_symm_apply]
  have hterm : ∀ a a' : Fin K, (N.W (g (a, b)) (g (a', b')) \ gP N g).card ≤
      (if a = a' then N.w (g (a, b)) (g (a, b')) else 0) +
      (if a < a' then (gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b') else 0) +
      (if a' < a then (gD2 N g (a', a, b, b')).card - gtt N g (a', a, b, b') else 0) := by
    intro a a'
    rcases lt_trichotomy a a' with hlt | rfl | hgt
    · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (not_lt_of_gt hlt), zero_add, add_zero]
      exact card_d1_sdiff N g (a, a', b, b')
    · rw [if_pos rfl, if_neg (lt_irrefl _), if_neg (lt_irrefl _), add_zero, add_zero]
      exact Finset.card_le_card Finset.sdiff_subset
    · rw [if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), if_pos hgt, add_zero, zero_add, N.W_comm]
      exact card_d2_sdiff N g (a', a, b, b')
  have h1 : (univ.biUnion (fun a => univ.biUnion (fun a' => N.W (g (a, b)) (g (a', b')) \ gP N g))).card ≤
      ∑ a, ∑ a', (N.W (g (a, b)) (g (a', b')) \ gP N g).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a _ => Finset.card_biUnion_le)
  have h2 := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin K))) =>
    Finset.sum_le_sum (fun a' (_ : a' ∈ (univ : Finset (Fin K))) => hterm a a'))
  have h3 : ∑ a : Fin K, ∑ a' : Fin K, (if a' < a then (gD2 N g (a', a, b, b')).card - gtt N g (a', a, b, b')
      else 0) = ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then (gD2 N g (a, a', b, b')).card -
        gtt N g (a, a', b, b') else 0) := Finset.sum_comm
  have h4 : ∑ a : Fin K, ∑ a' : Fin K, (if a = a' then N.w (g (a, b)) (g (a, b')) else 0) =
      ∑ a, N.w (g (a, b)) (g (a, b')) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h5 : ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ((gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) +
        ((gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) else 0) =
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then (gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b') else 0) +
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then (gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b') else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    split_ifs <;> simp
  simp only [Finset.sum_add_distrib] at h2
  rw [h3, h4] at h2
  rw [h5]
  have := Finset.card_le_card hsub
  omega

theorem col_bits (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (b b' : Fin K) (h : b < b') :
    ∑ γ ∈ univ.filter (fun γ : Rc K => (γ.2.2.1 = b ∧ γ.2.2.2 = b') ∨ (γ.2.2.1 = b' ∧ γ.2.2.2 = b)),
      (((gadCol N g π).I γ).card + if (gadCol N g π).ex γ = true then ((gadCol N g π).Pg γ).card else 0) ≤
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_10
    ∑ a, ∑ a', (if a < a' then (if π (a, a', b, b') = true then dbits (gtt N g (a, a', b, b'))
      else 2 * gtt N g (a, a', b, b')) else 0) := by
  classical
  have hbit : ∀ γ : Rc K, (((gadCol N g π).I γ).card +
      if (gadCol N g π).ex γ = true then ((gadCol N g π).Pg γ).card else 0) ≤
      (if π γ = true then dbits (gtt N g γ) else 2 * gtt N g γ) := by
    intro γ
    show ((if π γ = true then lowBits (gDD N) (dbits (gtt N g γ)) else (∅ : Finset (Fin (gDD N)))).card +
      if (!π γ) = true then (gPg N g γ).card else 0) ≤ _
    by_cases hπ : π γ = true
    · rw [if_pos hπ, if_pos hπ, hπ, card_lowBits (dbits_le_DD N g γ)]
      simp
    · rw [if_neg hπ, if_neg hπ, Bool.eq_false_of_not_eq_true hπ, Finset.card_empty, zero_add]
      simpa using card_pg_le N g γ
  have hz : ∀ γ : Rc K, ¬ (γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2) →
      (if π γ = true then dbits (gtt N g γ) else 2 * gtt N g γ) = 0 := by
    intro γ hv
    rw [gtt_invalid hv, dbits_zero]
    split_ifs <;> rfl
  rw [Finset.sum_filter]
  have hle : ∀ γ : Rc K, (if (γ.2.2.1 = b ∧ γ.2.2.2 = b') ∨ (γ.2.2.1 = b' ∧ γ.2.2.2 = b) then
      (((gadCol N g π).I γ).card + if (gadCol N g π).ex γ = true then ((gadCol N g π).Pg γ).card else 0)
      else 0) ≤
      (if γ.2.2.1 = b ∧ γ.2.2.2 = b' ∧ γ.1 < γ.2.1 then
        (if π γ = true then dbits (gtt N g γ) else 2 * gtt N g γ) else 0) := by
    intro γ
    by_cases hm : (γ.2.2.1 = b ∧ γ.2.2.2 = b') ∨ (γ.2.2.1 = b' ∧ γ.2.2.2 = b)
    · rw [if_pos hm]
      by_cases hv : γ.1 < γ.2.1 ∧ γ.2.2.1 < γ.2.2.2
      · rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos (show γ.2.2.1 = b ∧ γ.2.2.2 = b' ∧ γ.1 < γ.2.1 from ⟨h1, h2, hv.1⟩)]
          exact hbit γ
        · have := hv.2
          rw [h1, h2] at this
          exact absurd this (not_lt_of_gt h)
      · refine le_trans (hbit γ) ?_
        rw [hz γ hv]
        exact Nat.zero_le _
    · rw [if_neg hm]
      exact Nat.zero_le _
  refine le_trans (Finset.sum_le_sum fun γ _ => hle γ) (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b (fun b0 _ hne =>
    Finset.sum_eq_zero fun b0' _ => if_neg (fun h => hne h.1))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single b' (fun b0' _ hne => if_neg (fun h => hne h.2.1))
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases ha : a < a'
  · rw [if_pos ⟨rfl, rfl, ha⟩, if_pos ha]
  · rw [if_neg (fun h => ha h.2.2), if_neg ha]

/-- **The weights of the column network.** -/
theorem col_w (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (b b' : Fin K) (h : b < b') :
    ((gadCol N g π).M N (gadCol_ok N g π)).w b b' ≤
      ∑ a, N.w (g (a, b)) (g (a, b')) + ∑ a, ∑ a', (if a < a' then gfC N g π (a, a', b, b') else 0) := by
  have hM := (gadCol N g π).M_w N (gadCol_ok N g π) b b' (ne_of_lt h)
  have h1 := col_unpaired N g b b'
  have h2 := col_bits N g π b b' h
  have h3 : ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then gfC N g π (a, a', b, b') else 0) =
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ((gD1 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) +
        ((gD2 N g (a, a', b, b')).card - gtt N g (a, a', b, b')) else 0) +
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then (if π (a, a', b, b') = true then dbits (gtt N g (a, a', b, b'))
        else 2 * gtt N g (a, a', b, b')) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases ha : a < a'
    · rw [if_pos ha, if_pos ha, if_pos ha]
      rfl
    · rw [if_neg ha, if_neg ha, if_neg ha]
  rw [h3, ← add_assoc]
  exact le_trans hM (Nat.add_le_add h1 h2)

end weights2


/-!
# Lemma 7 in integers: one of the two block networks has a smaller potential
-/



open Finset

section pot

variable {K : ℕ}

private theorem wm__gh_jkivilin_03198308_10 : True := trivial

theorem tri_split (h : Fin K → Fin K → ℕ) :
    ∑ b, ∑ b', h b b' = ∑ b, h b b + ∑ b, ∑ b', (if b < b' then h b b' else 0) +
      ∑ b, ∑ b', (if b < b' then h b' b else 0) := by
  have hpt : ∀ b b' : Fin K, h b b' = (if b = b' then h b b else 0) + (if b < b' then h b b' else 0) +
      (if b' < b then h b b' else 0) := by
    intro b b'
    rcases lt_trichotomy b b' with hlt | rfl | hgt
    · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (not_lt_of_gt hlt)]; simp
    · simp
    · rw [if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), if_pos hgt]; simp
  have h1 : ∑ b, ∑ b', h b b' = ∑ b : Fin K, ∑ b' : Fin K, ((if b = b' then h b b else 0) +
      (if b < b' then h b b' else 0) + (if b' < b then h b b' else 0)) :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => hpt b b'
  have h2 : ∑ b : Fin K, ∑ b' : Fin K, (if b = b' then h b b else 0) = ∑ b, h b b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h3 : ∑ b : Fin K, ∑ b' : Fin K, (if b' < b then h b b' else 0) =
      ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then h b' b else 0) := Finset.sum_comm
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [h2, h3]

/-- Cauchy on `K ^ 2` terms: the diagonal terms once, the others in two halves. -/
theorem cauchy_half (c : Fin K → ℕ) (f : Fin K → Fin K → ℕ) :
    2 * (∑ b, c b + ∑ b, ∑ b', (if b < b' then f b b' else 0)) ^ 2 ≤
      K ^ 2 * (2 * ∑ b, c b ^ 2 + ∑ b, ∑ b', (if b < b' then f b b' ^ 2 else 0)) := by
  have h1 := tri_split (fun b b' : Fin K => if b = b' then 2 * c b else if b < b' then f b b' else f b' b)
  have h2 := tri_split (fun b b' : Fin K =>
    (if b = b' then 2 * c b else if b < b' then f b b' else f b' b) ^ 2)
  have e1 : ∀ b b' : Fin K, (if b < b' then (if b = b' then 2 * c b else if b < b' then f b b' else f b' b)
      else 0) = (if b < b' then f b b' else 0) := by
    intro b b'
    by_cases hb : b < b'
    · rw [if_pos hb, if_pos hb, if_neg (ne_of_lt hb), if_pos hb]
    · rw [if_neg hb, if_neg hb]
  have e2 : ∀ b b' : Fin K, (if b < b' then (if b' = b then 2 * c b' else if b' < b then f b' b else f b b')
      else 0) = (if b < b' then f b b' else 0) := by
    intro b b'
    by_cases hb : b < b'
    · rw [if_pos hb, if_pos hb, if_neg (ne_of_gt hb), if_neg (not_lt_of_gt hb)]
    · rw [if_neg hb, if_neg hb]
  have e3 : ∀ b b' : Fin K, (if b < b' then (if b = b' then 2 * c b else if b < b' then f b b' else f b' b) ^ 2
      else 0) = (if b < b' then f b b' ^ 2 else 0) := by
    intro b b'
    by_cases hb : b < b'
    · rw [if_pos hb, if_pos hb, if_neg (ne_of_lt hb), if_pos hb]
    · rw [if_neg hb, if_neg hb]
  have e4 : ∀ b b' : Fin K, (if b < b' then (if b' = b then 2 * c b' else if b' < b then f b' b else f b b') ^ 2
      else 0) = (if b < b' then f b b' ^ 2 else 0) := by
    intro b b'
    by_cases hb : b < b'
    · rw [if_pos hb, if_pos hb, if_neg (ne_of_gt hb), if_neg (not_lt_of_gt hb)]
    · rw [if_neg hb, if_neg hb]
  simp only [e1, e2, if_true] at h1
  simp only [e3, e4, if_true] at h2
  have h3 := nat_sq_sum_le (Finset.univ : Finset (Fin K × Fin K))
    (fun z => if z.1 = z.2 then 2 * c z.1 else if z.1 < z.2 then f z.1 z.2 else f z.2 z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h3
  simp only at h3
  rw [h1, h2] at h3
  have e5 : ∑ b : Fin K, 2 * c b = 2 * ∑ b, c b := by rw [Finset.mul_sum]
  have e6 : ∑ b : Fin K, (2 * c b) ^ 2 = 4 * ∑ b, c b ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e5, e6] at h3
  have hK : K * K = K ^ 2 := by ring
  rw [hK] at h3
  nlinarith [h3]

/-- The sum of all squared weights of the grid, split by the position of the pair of nodes. -/
theorem q_split (W : Fin K → Fin K → Fin K → Fin K → ℕ) (hsym : ∀ a b a' b', W a b a' b' = W a' b' a b) :
    2 * (∑ a, ∑ a', (if a < a' then ∑ b, W a b a' b else 0)) +
    2 * (∑ a, ∑ b, ∑ b', (if b < b' then W a b a b' else 0)) +
    2 * (∑ a, ∑ a', (if a < a' then ∑ b, ∑ b', (if b < b' then W a b a' b' + W a b' a' b else 0) else 0)) ≤
      ∑ a, ∑ a', ∑ b, ∑ b', W a b a' b' := by
  have h1 := tri_split (fun a a' : Fin K => ∑ b, ∑ b', W a b a' b')
  have h2 : ∀ a a' : Fin K, ∑ b, ∑ b', W a b a' b' = ∑ b, W a b a' b +
      ∑ b, ∑ b', (if b < b' then W a b a' b' else 0) + ∑ b, ∑ b', (if b < b' then W a b' a' b else 0) :=
    fun a a' => tri_split (fun b b' => W a b a' b')
  have h3 : ∀ a a' : Fin K, ∑ b : Fin K, ∑ b' : Fin K, W a' b a b' = ∑ b, ∑ b', W a b a' b' := by
    intro a a'
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => hsym a' b' a b
  have h4 : ∀ a a' : Fin K, ∑ b, W a b a' b + ∑ b, ∑ b', (if b < b' then W a b a' b' + W a b' a' b else 0) =
      ∑ b, ∑ b', W a b a' b' := by
    intro a a'
    have e : ∀ b b' : Fin K, (if b < b' then W a b a' b' + W a b' a' b else 0) =
        (if b < b' then W a b a' b' else 0) + (if b < b' then W a b' a' b else 0) := by
      intro b b'
      split_ifs <;> simp
    simp only [e, Finset.sum_add_distrib]
    rw [h2 a a']
    omega
  have h5 : ∀ a : Fin K, 2 * ∑ b, ∑ b', (if b < b' then W a b a b' else 0) ≤ ∑ b, ∑ b', W a b a b' := by
    intro a
    rw [h2 a a]
    have : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then W a b' a b else 0) =
        ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then W a b a b' else 0) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by rw [hsym a b' a b]
    rw [this]
    omega
  simp only [h3] at h1
  have h6 : ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', W a b a' b' else 0) =
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, W a b a' b else 0) +
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', (if b < b' then W a b a' b' + W a b' a' b else 0)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases ha : a < a'
    · rw [if_pos ha, if_pos ha, if_pos ha, h4]
    · rw [if_neg ha, if_neg ha, if_neg ha]
  have h7 : 2 * ∑ a : Fin K, ∑ b, ∑ b', (if b < b' then W a b a b' else 0) ≤
      ∑ a : Fin K, ∑ b, ∑ b', W a b a b' := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => h5 a
  rw [h1, h6]
  omega

end pot




open Finset

section pot2

variable {K : ℕ}

theorem sum2_le (x y z : Fin K → Fin K → ℕ) (h : ∀ i j, 25 * (x i j + y i j) ≤ 91 * z i j) :
    25 * (∑ i, ∑ j, x i j + ∑ i, ∑ j, y i j) ≤ 91 * ∑ i, ∑ j, z i j := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h i j

theorem ite_sum_le (c : Prop) [Decidable c] (X : Fin K → ℕ) :
    (if c then ∑ a, X a else 0) = ∑ a, (if c then X a else 0) := by
  split_ifs <;> simp

/-- **Lemma 7.** If the weights of the row network and of the column network are bounded as in (5), and
in every rectangle one of the two is cheap, then the sum of the two sums of squares is at most
`1.82 K ^ 2` times the old one. -/
theorem pot_main (w : Fin K → Fin K → Fin K → Fin K → ℕ) (hsym : ∀ a b a' b', w a b a' b' = w a' b' a b)
    (wr wc : Fin K → Fin K → ℕ) (hr0 : ∀ a, wr a a = 0) (hrs : ∀ a a', wr a a' = wr a' a)
    (hc0 : ∀ b, wc b b = 0) (hcs : ∀ b b', wc b b' = wc b' b)
    (fR fC : Fin K → Fin K → Fin K → Fin K → ℕ)
    (hr : ∀ a a', a < a' → wr a a' ≤ ∑ b, w a b a' b + ∑ b, ∑ b', (if b < b' then fR a a' b b' else 0))
    (hc : ∀ b b', b < b' → wc b b' ≤ ∑ a, w a b a b' + ∑ a, ∑ a', (if a < a' then fC a a' b b' else 0))
    (hp : ∀ a a' b b', a < a' → b < b' →
      25 * (fR a a' b b' ^ 2 + fC a a' b b' ^ 2) ≤ 91 * (w a b a' b' ^ 2 + w a b' a' b ^ 2)) :
    50 * (∑ a, ∑ a', wr a a' ^ 2 + ∑ b, ∑ b', wc b b' ^ 2) ≤
      91 * K ^ 2 * ∑ a, ∑ a', ∑ b, ∑ b', w a b a' b' ^ 2 := by
  -- the rows
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_11
  have qr : ∑ a, ∑ a', wr a a' ^ 2 = 2 * ∑ a, ∑ a', (if a < a' then wr a a' ^ 2 else 0) := by
    rw [tri_split (fun a a' => wr a a' ^ 2)]
    have h0 : ∑ a : Fin K, wr a a ^ 2 = 0 := Finset.sum_eq_zero fun a _ => by rw [hr0]; rfl
    have e : ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then wr a' a ^ 2 else 0) =
        ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then wr a a' ^ 2 else 0) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by rw [hrs a' a]
    rw [h0, e]
    omega
  have br : ∀ a a', a < a' → 2 * wr a a' ^ 2 ≤ K ^ 2 * (2 * ∑ b, w a b a' b ^ 2 +
      ∑ b, ∑ b', (if b < b' then fR a a' b b' ^ 2 else 0)) := fun a a' h =>
    le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hr a a' h) 2))
      (cauchy_half (fun b => w a b a' b) (fun b b' => fR a a' b b'))
  have Qr : ∑ a, ∑ a', wr a a' ^ 2 ≤ K ^ 2 * (2 * ∑ a, ∑ a', (if a < a' then ∑ b, w a b a' b ^ 2 else 0) +
      ∑ a, ∑ a', (if a < a' then ∑ b, ∑ b', (if b < b' then fR a a' b b' ^ 2 else 0) else 0)) := by
    rw [qr]
    have e1 : ∀ a a' : Fin K, (if a < a' then K ^ 2 * (2 * ∑ b, w a b a' b ^ 2 +
          ∑ b, ∑ b', (if b < b' then fR a a' b b' ^ 2 else 0)) else 0) =
        K ^ 2 * (2 * (if a < a' then ∑ b, w a b a' b ^ 2 else 0) +
          (if a < a' then ∑ b, ∑ b', (if b < b' then fR a a' b b' ^ 2 else 0) else 0)) := by
      intro a a'
      split_ifs <;> simp
    have e2 : ∀ a a' : Fin K, (if a < a' then 2 * wr a a' ^ 2 else 0) =
        2 * (if a < a' then wr a a' ^ 2 else 0) := by
      intro a a'
      split_ifs <;> simp
    have h1 : ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then 2 * wr a a' ^ 2 else 0) ≤
        ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then K ^ 2 * (2 * ∑ b, w a b a' b ^ 2 +
          ∑ b, ∑ b', (if b < b' then fR a a' b b' ^ 2 else 0)) else 0) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => ?_
      by_cases h : a < a'
      · rw [if_pos h, if_pos h]; exact br a a' h
      · rw [if_neg h, if_neg h]
    simp only [e1, e2, ← Finset.mul_sum, Finset.sum_add_distrib] at h1
    exact h1
  -- the columns
  have qc : ∑ b, ∑ b', wc b b' ^ 2 = 2 * ∑ b, ∑ b', (if b < b' then wc b b' ^ 2 else 0) := by
    rw [tri_split (fun b b' => wc b b' ^ 2)]
    have h0 : ∑ b : Fin K, wc b b ^ 2 = 0 := Finset.sum_eq_zero fun b _ => by rw [hc0]; rfl
    have e : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then wc b' b ^ 2 else 0) =
        ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then wc b b' ^ 2 else 0) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by rw [hcs b' b]
    rw [h0, e]
    omega
  have bc : ∀ b b', b < b' → 2 * wc b b' ^ 2 ≤ K ^ 2 * (2 * ∑ a, w a b a b' ^ 2 +
      ∑ a, ∑ a', (if a < a' then fC a a' b b' ^ 2 else 0)) := fun b b' h =>
    le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hc b b' h) 2))
      (cauchy_half (fun a => w a b a b') (fun a a' => fC a a' b b'))
  have Qc : ∑ b, ∑ b', wc b b' ^ 2 ≤ K ^ 2 * (2 * ∑ b, ∑ b', (if b < b' then ∑ a, w a b a b' ^ 2 else 0) +
      ∑ b, ∑ b', (if b < b' then ∑ a, ∑ a', (if a < a' then fC a a' b b' ^ 2 else 0) else 0)) := by
    rw [qc]
    have e1 : ∀ b b' : Fin K, (if b < b' then K ^ 2 * (2 * ∑ a, w a b a b' ^ 2 +
          ∑ a, ∑ a', (if a < a' then fC a a' b b' ^ 2 else 0)) else 0) =
        K ^ 2 * (2 * (if b < b' then ∑ a, w a b a b' ^ 2 else 0) +
          (if b < b' then ∑ a, ∑ a', (if a < a' then fC a a' b b' ^ 2 else 0) else 0)) := by
      intro b b'
      split_ifs <;> simp
    have e2 : ∀ b b' : Fin K, (if b < b' then 2 * wc b b' ^ 2 else 0) =
        2 * (if b < b' then wc b b' ^ 2 else 0) := by
      intro b b'
      split_ifs <;> simp
    have h1 : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then 2 * wc b b' ^ 2 else 0) ≤
        ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then K ^ 2 * (2 * ∑ a, w a b a b' ^ 2 +
          ∑ a, ∑ a', (if a < a' then fC a a' b b' ^ 2 else 0)) else 0) := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
      by_cases h : b < b'
      · rw [if_pos h, if_pos h]; exact bc b b' h
      · rw [if_neg h, if_neg h]
    simp only [e1, e2, ← Finset.mul_sum, Finset.sum_add_distrib] at h1
    exact h1
  -- the column sums in the order of the rows
  have eAc : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then ∑ a, w a b a b' ^ 2 else 0) =
      ∑ a : Fin K, ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then w a b a b' ^ 2 else 0) := by
    simp only [ite_sum_le]
    exact (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm
  have eFc : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then ∑ a, ∑ a', (if a < a' then fC a a' b b' ^ 2 else 0)
        else 0) =
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', (if b < b' then fC a a' b b' ^ 2 else 0)
        else 0) := by
    have eL : ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then ∑ a, ∑ a', (if a < a' then fC a a' b b' ^ 2 else 0)
          else 0) =
        ∑ b : Fin K, ∑ b' : Fin K, ∑ a : Fin K, ∑ a' : Fin K,
          (if a < a' then (if b < b' then fC a a' b b' ^ 2 else 0) else 0) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      by_cases hb : b < b' <;> simp [hb]
    have eR : ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', (if b < b' then fC a a' b b' ^ 2 else 0)
          else 0) =
        ∑ a : Fin K, ∑ a' : Fin K, ∑ b : Fin K, ∑ b' : Fin K,
          (if a < a' then (if b < b' then fC a a' b b' ^ 2 else 0) else 0) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      by_cases ha : a < a' <;> simp [ha]
    rw [eL, eR]
    calc ∑ b : Fin K, ∑ b' : Fin K, ∑ a : Fin K, ∑ a' : Fin K,
          (if a < a' then (if b < b' then fC a a' b b' ^ 2 else 0) else 0)
        = ∑ b : Fin K, ∑ a : Fin K, ∑ b' : Fin K, ∑ a' : Fin K,
          (if a < a' then (if b < b' then fC a a' b b' ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a : Fin K, ∑ b : Fin K, ∑ b' : Fin K, ∑ a' : Fin K,
          (if a < a' then (if b < b' then fC a a' b b' ^ 2 else 0) else 0) := Finset.sum_comm
      _ = ∑ a : Fin K, ∑ b : Fin K, ∑ a' : Fin K, ∑ b' : Fin K,
          (if a < a' then (if b < b' then fC a a' b b' ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a : Fin K, ∑ a' : Fin K, ∑ b : Fin K, ∑ b' : Fin K,
          (if a < a' then (if b < b' then fC a a' b b' ^ 2 else 0) else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
  -- the rectangles
  have hF : 25 * (∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', (if b < b' then fR a a' b b' ^ 2 else 0)
        else 0) +
      ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', (if b < b' then fC a a' b b' ^ 2 else 0) else 0)) ≤
      91 * ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b',
        (if b < b' then w a b a' b' ^ 2 + w a b' a' b ^ 2 else 0) else 0) := by
    apply sum2_le
    intro a a'
    by_cases h : a < a'
    · rw [if_pos h, if_pos h, if_pos h]
      apply sum2_le
      intro b b'
      by_cases hb : b < b'
      · rw [if_pos hb, if_pos hb, if_pos hb]
        exact hp a a' b b' h hb
      · rw [if_neg hb, if_neg hb, if_neg hb]
    · rw [if_neg h, if_neg h, if_neg h]
  have hq := q_split (fun a b a' b' => w a b a' b' ^ 2) (fun a b a' b' => by
    show w a b a' b' ^ 2 = w a' b' a b ^ 2
    rw [hsym a b a' b'])
  rw [eFc] at Qc
  rw [eAc] at Qc
  generalize ∑ a : Fin K, ∑ a' : Fin K, wr a a' ^ 2 = QR at Qr ⊢
  generalize ∑ b : Fin K, ∑ b' : Fin K, wc b b' ^ 2 = QC at Qc ⊢
  generalize ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, w a b a' b ^ 2 else 0) = AR at Qr hq
  generalize ∑ a : Fin K, ∑ b : Fin K, ∑ b' : Fin K, (if b < b' then w a b a b' ^ 2 else 0) = AC at Qc hq
  generalize ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', (if b < b' then fR a a' b b' ^ 2 else 0)
    else 0) = FR at Qr hF
  generalize ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b', (if b < b' then fC a a' b b' ^ 2 else 0)
    else 0) = FC at Qc hF
  generalize ∑ a : Fin K, ∑ a' : Fin K, (if a < a' then ∑ b, ∑ b',
    (if b < b' then w a b a' b' ^ 2 + w a b' a' b ^ 2 else 0) else 0) = DS at hF hq
  generalize ∑ a : Fin K, ∑ a' : Fin K, ∑ b : Fin K, ∑ b' : Fin K, w a b a' b' ^ 2 = Q at hq ⊢
  have h1 : 50 * (QR + QC) ≤ K ^ 2 * (50 * (2 * AR + FR + (2 * AC + FC))) := by
    have := Nat.add_le_add Qr Qc
    calc 50 * (QR + QC) ≤ 50 * (K ^ 2 * (2 * AR + FR) + K ^ 2 * (2 * AC + FC)) := Nat.mul_le_mul_left _ this
      _ = K ^ 2 * (50 * (2 * AR + FR + (2 * AC + FC))) := by ring
  have h2 : 50 * (2 * AR + FR + (2 * AC + FC)) ≤ 91 * Q := by omega
  calc 50 * (QR + QC) ≤ K ^ 2 * (50 * (2 * AR + FR + (2 * AC + FC))) := h1
    _ ≤ K ^ 2 * (91 * Q) := Nat.mul_le_mul_left _ h2
    _ = 91 * K ^ 2 * Q := by ring

end pot2


/-!
# One level: for every choice a network on the rows or on the columns with a smaller potential
-/



open Finset

section level

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  {K : ℕ} [Invertible (2 : A)]

private theorem wm__gh_jkivilin_03198308_11 : True := trivial

theorem five_dbits (t : ℕ) : 5 * dbits t ≤ 9 * t := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    rw [dbits_zero]
  · have := dbits_le h
    omega

/-- In a rectangle one of the two networks is cheap. -/
theorem rect_pot (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (π : Rc K → Bool) (a a' b b' : Fin K)
    (ha : a < a') (hb : b < b') :
    25 * (gfR N g π (a, a', b, b') ^ 2 + gfC N g π (a, a', b, b') ^ 2) ≤
      91 * (N.w (g (a, b)) (g (a', b')) ^ 2 + N.w (g (a, b')) (g (a', b)) ^ 2) := by
  have ht : gtt N g (a, a', b, b') = min (gD1 N g (a, a', b, b')).card (gD2 N g (a, a', b, b')).card := by
    unfold gtt
    rw [if_pos ⟨ha, hb⟩]
  have e1 : N.w (g (a, b)) (g (a', b')) = (gD1 N g (a, a', b, b')).card := rfl
  have e2 : N.w (g (a, b')) (g (a', b)) = (gD2 N g (a, a', b, b')).card := rfl
  rw [e1, e2]
  unfold gfR gfC
  rw [ht]
  generalize (gD1 N g (a, a', b, b')).card = d1
  generalize (gD2 N g (a, a', b, b')).card = d2
  rcases le_total d1 d2 with h | h
  · rw [min_eq_left h]
    have h5 := five_dbits d1
    by_cases hπ : π (a, a', b, b') = true
    · rw [if_pos hπ, if_pos hπ]
      have := pot_rect d2 d1 (d1 - d1 + (d2 - d1) + dbits d1) (d1 - d1 + (d2 - d1) + 2 * d1) (by omega) (by omega)
      linarith
    · rw [if_neg hπ, if_neg hπ]
      have := pot_rect d2 d1 (d1 - d1 + (d2 - d1) + dbits d1) (d1 - d1 + (d2 - d1) + 2 * d1) (by omega) (by omega)
      linarith
  · rw [min_eq_right h]
    have h5 := five_dbits d2
    by_cases hπ : π (a, a', b, b') = true
    · rw [if_pos hπ, if_pos hπ]
      have := pot_rect d1 d2 (d1 - d2 + (d2 - d2) + dbits d2) (d1 - d2 + (d2 - d2) + 2 * d2) (by omega) (by omega)
      linarith
    · rw [if_neg hπ, if_neg hπ]
      have := pot_rect d1 d2 (d1 - d2 + (d2 - d2) + dbits d2) (d1 - d2 + (d2 - d2) + 2 * d2) (by omega) (by omega)
      linarith

/-- The sum of the squared weights in grid coordinates. -/
theorem Q_grid (N : Net E ι A) (g : Fin K × Fin K ≃ ι) :
    N.Q = ∑ a, ∑ a', ∑ b, ∑ b', N.w (g (a, b)) (g (a', b')) ^ 2 := by
  unfold Net.Q
  have h1 : ∀ f : ι → ℕ, ∑ s, f s = ∑ a, ∑ b, f (g (a, b)) := by
    intro f
    rw [← Equiv.sum_comp g f, Fintype.sum_prod_type]
  calc ∑ s, ∑ t, N.w s t ^ 2 = ∑ a, ∑ b, ∑ t, N.w (g (a, b)) t ^ 2 := h1 _
    _ = ∑ a, ∑ b, ∑ a', ∑ b', N.w (g (a, b)) (g (a', b')) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 _
    _ = ∑ a, ∑ a', ∑ b, ∑ b', N.w (g (a, b)) (g (a', b')) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The wires with an end in a row, or in a column, are at most `sqrt (K ^ 3 Q)`. -/
theorem block_ends (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (β : ι → Fin K)
    (hβ : ∀ s t, β s = β t → (g.symm s).1 = (g.symm t).1 ∨ (g.symm s).2 = (g.symm t).2 → False ∨ True)
    (hinj : ∀ k : Fin K, (univ.filter (fun s => β s = k)).card ≤ K) (k : Fin K) :
    (N.S.filter (fun e => β (N.p e) = k ∨ β (N.q e) = k)).card ≤ Nat.sqrt (K ^ 3 * N.Q) := by
  rw [Nat.le_sqrt']
  have h := N.ends_sq (univ.filter (fun s => β s = k))
  have hc : Fintype.card ι = K * K := by
    rw [Fintype.card_congr g.symm, Fintype.card_prod, Fintype.card_fin]
  have e : N.S.filter (fun e => N.p e ∈ univ.filter (fun s => β s = k) ∨ N.q e ∈ univ.filter (fun s => β s = k)) =
      N.S.filter (fun e => β (N.p e) = k ∨ β (N.q e) = k) := by
    ext e
    simp
  rw [e, hc] at h
  refine le_trans h ?_
  have := hinj k
  calc (univ.filter (fun s => β s = k)).card * (K * K) * N.Q ≤ K * (K * K) * N.Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    _ = K ^ 3 * N.Q := by ring

theorem row_card (g : Fin K × Fin K ≃ ι) (k : Fin K) :
    (univ.filter (fun s : ι => (g.symm s).1 = k)).card ≤ K := by
  have := Finset.card_le_card_of_injOn (s := univ.filter (fun s : ι => (g.symm s).1 = k))
    (t := (univ : Finset (Fin K))) (fun s => (g.symm s).2) (fun _ _ => Finset.mem_univ _) (by
      intro s hs t ht h
      have hs' := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
      have ht' := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
      exact g.symm.injective (Prod.ext (hs'.trans ht'.symm) h))
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem col_card (g : Fin K × Fin K ≃ ι) (k : Fin K) :
    (univ.filter (fun s : ι => (g.symm s).2 = k)).card ≤ K := by
  have := Finset.card_le_card_of_injOn (s := univ.filter (fun s : ι => (g.symm s).2 = k))
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_12
    (t := (univ : Finset (Fin K))) (fun s => (g.symm s).1) (fun _ _ => Finset.mem_univ _) (by
      intro s hs t ht h
      have hs' := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
      have ht' := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
      exact g.symm.injective (Prod.ext h (hs'.trans ht'.symm)))
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- **One level.** For every choice there is a network on `K` nodes with the value of that choice, a
potential smaller by the factor `0.91` (squared), and node functions that cost `2 ^ sqrt (K ^ 3 Q)` times
more. -/
theorem level (N : Net E ι A) (g : Fin K × Fin K ≃ ι) (cm : CostModel A) (h2 : (⅟2 : A) ∈ cm.K) (T : ℕ)
    (hT : ∀ s x, cm.Cost (N.F s x) T) (π : Rc K → Bool) :
    ∃ N' : Net ((E × Fin 3) ⊕ (Rc K × Fin (gDD N))) (Fin K) A,
      N'.val = Zg N g π ∧ 100 * N'.Q ≤ 91 * K ^ 2 * N.Q ∧
      ∀ k x, cm.Cost (N'.F k x) (2 ^ Nat.sqrt (K ^ 3 * N.Q) * (K ^ 2 * (T + 2) + 6 * K ^ 4 + 3) + 1) := by
  have hpot := pot_main (fun a b a' b' => N.w (g (a, b)) (g (a', b'))) (fun a b a' b' => N.w_comm _ _)
    ((gadRow N g π).M N (gadRow_ok N g π)).w ((gadCol N g π).M N (gadCol_ok N g π)).w
    (fun a => Net.w_self _ a) (fun a a' => Net.w_comm _ a a') (fun b => Net.w_self _ b)
    (fun b b' => Net.w_comm _ b b') (fun a a' b b' => gfR N g π (a, a', b, b'))
    (fun a a' b b' => gfC N g π (a, a', b, b')) (fun a a' h => row_w N g π a a' h)
    (fun b b' h => col_w N g π b b' h) (fun a a' b b' ha hb => rect_pot N g π a a' b b' ha hb)
  rw [← Q_grid N g] at hpot
  have hcι : Fintype.card ι = K ^ 2 := by
    rw [Fintype.card_congr g.symm, Fintype.card_prod, Fintype.card_fin]; ring
  have hcΓ : Fintype.card (Rc K) = K ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hmemR : ∀ γ z u, (gadRow N g π).G γ z u ∈ cm.K := by
    intro γ z u
    show (if π γ = true then (1 : A) else _) ∈ cm.K
    split_ifs
    · exact cm.K.one_mem
    · rcases decW (WR (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z with _ | ω
      · exact cm.K.zero_mem
      · exact aR_mem cm.K h2 _ _ _ _
  have hmemR' : ∀ γ z u l, (gadRow N g π).H γ z u l ∈ cm.K := by
    intro γ z u l
    show (if π γ = true then _ else _) ∈ cm.K
    split_ifs
    · exact colP_mem cm.K h2 _ _ _ _ _
    · rcases decW (WR (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z with _ | ω
      · exact cm.K.zero_mem
      · exact bR_mem cm.K h2 _ _ _ _
  have hmemC : ∀ γ z u, (gadCol N g π).G γ z u ∈ cm.K := by
    intro γ z u
    show (if π γ = true then _ else (1 : A)) ∈ cm.K
    split_ifs
    · rcases decW (WC (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z with _ | ω
      · exact cm.K.zero_mem
      · exact aC_mem cm.K h2 _ _ _ _
    · exact cm.K.one_mem
  have hmemC' : ∀ γ z u l, (gadCol N g π).H γ z u l ∈ cm.K := by
    intro γ z u l
    show (if π γ = true then _ else _) ∈ cm.K
    split_ifs
    · rcases decW (WC (gtt N g γ)) (lowBits (gDD N) (dbits (gtt N g γ))) z with _ | ω
      · exact cm.K.zero_mem
      · exact bC_mem cm.K h2 _ _ _ _
    · exact rowP_mem cm.K h2 _ _ _ _ _
  have hendR : ∀ k : Fin K, (N.S.filter (fun e => (g.symm (N.p e)).1 = k ∨ (g.symm (N.q e)).1 = k)).card ≤
      Nat.sqrt (K ^ 3 * N.Q) := fun k =>
    block_ends N g (fun s => (g.symm s).1) (fun _ _ _ _ => Or.inr trivial) (row_card g) k
  have hendC : ∀ k : Fin K, (N.S.filter (fun e => (g.symm (N.p e)).2 = k ∨ (g.symm (N.q e)).2 = k)).card ≤
      Nat.sqrt (K ^ 3 * N.Q) := fun k =>
    block_ends N g (fun s => (g.symm s).2) (fun _ _ _ _ => Or.inr trivial) (col_card g) k
  by_cases hmin : ((gadRow N g π).M N (gadRow_ok N g π)).Q ≤ ((gadCol N g π).M N (gadCol_ok N g π)).Q
  · have hQ : 100 * ((gadRow N g π).M N (gadRow_ok N g π)).Q ≤ 91 * K ^ 2 * N.Q := by
      have e1 : ((gadRow N g π).M N (gadRow_ok N g π)).Q =
          ∑ a, ∑ a', ((gadRow N g π).M N (gadRow_ok N g π)).w a a' ^ 2 := rfl
      have e2 : ((gadCol N g π).M N (gadCol_ok N g π)).Q =
          ∑ b, ∑ b', ((gadCol N g π).M N (gadCol_ok N g π)).w b b' ^ 2 := rfl
      rw [e1, e2] at hmin
      rw [e1]
      omega
    refine ⟨(gadRow N g π).M N (gadRow_ok N g π), ?_, hQ, ?_⟩
    · exact (Gad.M_val _ N _).trans (rows_Z N g π)
    · intro k x
      have hc := (gadRow N g π).M_cost cm N (gadRow_ok N g π) T hT hmemR hmemR' k x
      rw [hcι, hcΓ] at hc
      refine cm.mono hc ?_
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hendR k)
      exact Nat.succ_le_succ (Nat.mul_le_mul_right _ this)
  · have hQ : 100 * ((gadCol N g π).M N (gadCol_ok N g π)).Q ≤ 91 * K ^ 2 * N.Q := by
      have e1 : ((gadRow N g π).M N (gadRow_ok N g π)).Q =
          ∑ a, ∑ a', ((gadRow N g π).M N (gadRow_ok N g π)).w a a' ^ 2 := rfl
      have e2 : ((gadCol N g π).M N (gadCol_ok N g π)).Q =
          ∑ b, ∑ b', ((gadCol N g π).M N (gadCol_ok N g π)).w b b' ^ 2 := rfl
      rw [e1, e2] at hmin
      rw [e2]
      omega
    refine ⟨(gadCol N g π).M N (gadCol_ok N g π), ?_, hQ, ?_⟩
    · exact (Gad.M_val _ N _).trans (cols_Z N g π)
    · intro k x
      have hc := (gadCol N g π).M_cost cm N (gadCol_ok N g π) T hT hmemC hmemC' k x
      rw [hcι, hcΓ] at hc
      refine cm.mono hc ?_
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hendC k)
      exact Nat.succ_le_succ (Nat.mul_le_mul_right _ this)

end level


/-!
# The chain of levels, in natural numbers
-/



open Finset

section chain

/-- The numerators of the exponent: `Am m / 50 ^ m` bounds the exponent per unit of potential. -/
def Am : ℕ → ℕ
  | 0 => 1
  | m + 1 => 48 * Am m + 50 * 25 ^ m

private theorem wm__gh_jkivilin_03198308_12 : True := trivial

theorem Am_le (m : ℕ) : Am m + 3 * 25 ^ m ≤ 4 * 48 ^ m := by
  induction m with
  | zero => simp [Am]
  | succ m ih =>
    have h1 : (25 : ℕ) ^ (m + 1) = 25 * 25 ^ m := pow_succ' 25 m
    have h2 : (48 : ℕ) ^ (m + 1) = 48 * 48 ^ m := pow_succ' 48 m
    show 48 * Am m + 50 * 25 ^ m + 3 * 25 ^ (m + 1) ≤ 4 * 48 ^ (m + 1)
    rw [h1, h2]
    omega

theorem two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
      omega

theorem four_pow_le (m : ℕ) : 4 ^ m ≤ 2 ^ 2 ^ m := by
  have : (4 : ℕ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  rw [this]
  exact Nat.pow_le_pow_right (by norm_num) (two_mul_le_two_pow m)

theorem exp_step (m B x' p q : ℕ) (hq : 0 < q) (hB : B * q * 2 ^ m ≤ p)
    (hx : x' * (25 * q * 50 ^ m) ≤ Am m * (24 * p)) : B + x' ≤ Am (m + 1) * p / (q * 50 ^ (m + 1)) := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have e : (50 : ℕ) ^ m = 2 ^ m * 25 ^ m := by rw [← mul_pow]; norm_num
  have h1 : B * (q * 50 ^ (m + 1)) = (B * q * 2 ^ m) * (25 ^ m * 50) := by rw [pow_succ, e]; ring
  have h2 : x' * (q * 50 ^ (m + 1)) = (x' * (25 * q * 50 ^ m)) * 2 := by rw [pow_succ]; ring
  show (B + x') * (q * 50 ^ (m + 1)) ≤ (48 * Am m + 50 * 25 ^ m) * p
  calc (B + x') * (q * 50 ^ (m + 1)) = (B * q * 2 ^ m) * (25 ^ m * 50) + (x' * (25 * q * 50 ^ m)) * 2 := by
        rw [add_mul, h1, h2]
    _ ≤ p * (25 ^ m * 50) + (Am m * (24 * p)) * 2 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hB) (Nat.mul_le_mul_right _ hx)
    _ = (48 * Am m + 50 * 25 ^ m) * p := by ring

theorem pot_step (P P' p q : ℕ) (h : 100 * P' ≤ 91 * P) (hP : P * q ^ 2 ≤ p ^ 2) :
    P' * (25 * q) ^ 2 ≤ (24 * p) ^ 2 := by
  have a := Nat.mul_le_mul_right (625 * q ^ 2) h
  have b := Nat.mul_le_mul_left (91 * 625) hP
  nlinarith [a, b]

theorem b_step (B K Q q p m : ℕ) (hB : B ^ 2 ≤ K ^ 3 * Q) (hP : K ^ 4 * Q * q ^ 2 ≤ p ^ 2)
    (hK : 4 ^ m ≤ K) : B * q * 2 ^ m ≤ p := by
  have h4 : ((2 : ℕ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have : (B * q * 2 ^ m) ^ 2 ≤ p ^ 2 := by
    calc (B * q * 2 ^ m) ^ 2 = B ^ 2 * q ^ 2 * 4 ^ m := by rw [mul_pow, mul_pow, h4]
      _ ≤ (K ^ 3 * Q) * q ^ 2 * K := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) hK
      _ = K ^ 4 * Q * q ^ 2 := by ring
      _ ≤ p ^ 2 := hP
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this

variable {A : Type*} [CommRing A]

/-- The squared potential. -/
def Net.P {E ι : Type} [Fintype ι] [DecidableEq ι] (N : Net E ι A) : ℕ := Fintype.card ι ^ 2 * N.Q

/-- The sum over all bits, without any saving. -/
theorem brute (cm : CostModel A) {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (N : Net E ι A) (T : ℕ) (hT : ∀ s x, cm.Cost (N.F s x) T) :
    cm.Cost N.val (2 ^ N.S.card * (Fintype.card ι * (T + 2) + 1 + 2) + 1) := by
  have h := cm.sum (cube N.S) (fun x => ∏ s, N.F s x) (fun _ => ∑ _s : ι, (T + 2) + 1)
    (fun x _ => cm.prod univ (fun s => N.F s x) (fun _ => T) (fun s _ => hT s x))
  rw [Finset.sum_const, card_cube, smul_eq_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  exact h

theorem card_S_sq {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] (N : Net E ι A) :
    N.S.card ^ 2 ≤ N.P := by
  have h := N.ends_sq univ
  have e : N.S.filter (fun e => N.p e ∈ (univ : Finset ι) ∨ N.q e ∈ (univ : Finset ι)) = N.S := by
    ext e; simp
  rw [e, Finset.card_univ] at h
  unfold Net.P
  calc N.S.card ^ 2 ≤ Fintype.card ι * Fintype.card ι * N.Q := h
    _ = Fintype.card ι ^ 2 * N.Q := by ring

/-- **The chain.** A network on `2 ^ 2 ^ m` nodes with squared potential at most `(p / q) ^ 2` and node
functions of cost `T` has a value of cost `C (T + 1) 2 ^ (Am m p / (q 50 ^ m))`. -/
theorem chain : ∀ m : ℕ, ∃ C : ℕ, ∀ (B : Type*) [CommRing B] [Invertible (2 : B)] (cm : CostModel B),
    (⅟2 : B) ∈ cm.K →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Type) [Fintype E] [DecidableEq E] (N : Net E ι B)
      (T p q : ℕ), Fintype.card ι = 2 ^ 2 ^ m → (∀ s x, cm.Cost (N.F s x) T) → N.P * q ^ 2 ≤ p ^ 2 →
      0 < q → cm.Cost N.val (C * (T + 1) * 2 ^ (Am m * p / (q * 50 ^ m))) := by
  intro m
  induction m with
  | zero =>
    refine ⟨8, ?_⟩
    intro B _ _ cm h2 ι _ _ E _ _ N T p q hc hT hP hq
    have hb := brute cm N T hT
    refine cm.mono hb ?_
    have hS : N.S.card ≤ Am 0 * p / (q * 50 ^ 0) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have h1 := card_S_sq N
      have : (N.S.card * q) ^ 2 ≤ p ^ 2 := by
        calc (N.S.card * q) ^ 2 = N.S.card ^ 2 * q ^ 2 := by ring
          _ ≤ N.P * q ^ 2 := Nat.mul_le_mul_right _ h1
          _ ≤ p ^ 2 := hP
      have := (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      simpa [Am] using this
    have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hS
    have h3 : 1 ≤ 2 ^ (Am 0 * p / (q * 50 ^ 0)) := Nat.one_le_two_pow
    rw [hc]
    generalize 2 ^ (Am 0 * p / (q * 50 ^ 0)) = X at h1 h3 ⊢
    generalize 2 ^ N.S.card = Y at h1 ⊢
    norm_num
    nlinarith [Nat.mul_le_mul_right (2 * T + 7) h1]
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2 ^ ((2 ^ 2 ^ m) ^ 4) * (C * (2 * (2 ^ 2 ^ m) ^ 2 + 6 * (2 ^ 2 ^ m) ^ 4 + 5) + 2) + 1, ?_⟩
    intro B _ _ cm h2 ι _ _ E _ _ N T p q hc hT hP hq
    generalize hK : 2 ^ 2 ^ m = K at hC hc ⊢
    have hcard : Fintype.card ι = K * K := by
      rw [hc, ← hK, pow_succ, pow_mul]; ring
    have hcard' : Fintype.card (Fin K × Fin K) = Fintype.card ι := by
      rw [hcard, Fintype.card_prod, Fintype.card_fin]
    let g : Fin K × Fin K ≃ ι := Fintype.equivOfCardEq hcard'
    have hNP : N.P = K ^ 4 * N.Q := by
      unfold Net.P
      rw [hcard]; ring
    have hexp := grid_expand N g
    -- one choice
    have hone : ∀ π : Rc K → Bool, cm.Cost (Zg N g π)
        (C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1) * 2 ^ (Am (m + 1) * p / (q * 50 ^ (m + 1)))) := by
      intro π
      obtain ⟨N', hval, hQ, hcost⟩ := level N g cm h2 T hT π
      have hP' : N'.P * (25 * q) ^ 2 ≤ (24 * p) ^ 2 := by
        apply pot_step N.P N'.P p q _ hP
        unfold Net.P
        rw [Fintype.card_fin, hcard]
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_13
        calc 100 * (K ^ 2 * N'.Q) = K ^ 2 * (100 * N'.Q) := by ring
          _ ≤ K ^ 2 * (91 * K ^ 2 * N.Q) := Nat.mul_le_mul_left _ hQ
          _ = 91 * ((K * K) ^ 2 * N.Q) := by ring
      have hrec := hC B cm h2 (Fin K) _ N' _ (24 * p) (25 * q) (by rw [Fintype.card_fin]) hcost hP' (by omega)
      rw [hval] at hrec
      refine cm.mono hrec ?_
      have hB : Nat.sqrt (K ^ 3 * N.Q) * q * 2 ^ m ≤ p :=
        b_step _ K N.Q q p m (Nat.sqrt_le' _) (by rw [← hNP]; exact hP) (by rw [← hK]; exact four_pow_le m)
      have hx : Am m * (24 * p) / (25 * q * 50 ^ m) * (25 * q * 50 ^ m) ≤ Am m * (24 * p) :=
        Nat.div_mul_le_self _ _
      have hsum := exp_step m _ _ p q hq hB hx
      have hpow := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hsum
      rw [pow_add] at hpow
      have hY : 1 ≤ 2 ^ Nat.sqrt (K ^ 3 * N.Q) := Nat.one_le_two_pow
      generalize 2 ^ Nat.sqrt (K ^ 3 * N.Q) = Y at hpow hY ⊢
      generalize 2 ^ (Am m * (24 * p) / (25 * q * 50 ^ m)) = X' at hpow ⊢
      generalize 2 ^ (Am (m + 1) * p / (q * 50 ^ (m + 1))) = X at hpow ⊢
      have h5 : Y * (K ^ 2 * (T + 2) + 6 * K ^ 4 + 3) + 1 + 1 ≤ Y * ((2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1)) := by
        nlinarith [Nat.zero_le (K ^ 2 * T), Nat.zero_le (K ^ 4 * T), Nat.zero_le T]
      calc C * (Y * (K ^ 2 * (T + 2) + 6 * K ^ 4 + 3) + 1 + 1) * X'
          ≤ C * (Y * ((2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1))) * X' :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)
        _ = C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1) * (Y * X') := by ring
        _ ≤ C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1) * X := Nat.mul_le_mul_left _ hpow
    rw [hexp]
    have hs := cm.sum (univ : Finset (Rc K → Bool)) (fun π => Zg N g π)
      (fun _ => C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1) * 2 ^ (Am (m + 1) * p / (q * 50 ^ (m + 1))))
      (fun π _ => hone π)
    refine cm.mono hs ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcp : Fintype.card (Rc K → Bool) = 2 ^ K ^ 4 := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
      congr 1; ring
    rw [hcp]
    have hX : 1 ≤ 2 ^ (Am (m + 1) * p / (q * 50 ^ (m + 1))) := Nat.one_le_two_pow
    generalize 2 ^ (Am (m + 1) * p / (q * 50 ^ (m + 1))) = X at hX ⊢
    generalize 2 ^ K ^ 4 = Z
    have hT1 : 1 ≤ (T + 1) * X := Nat.mul_pos (by omega) hX
    calc Z * (C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1) * X + 2) + 1
        ≤ Z * (C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * ((T + 1) * X) + 2 * ((T + 1) * X)) + 1 * ((T + 1) * X) := by
          have : C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * (T + 1) * X = C * (2 * K ^ 2 + 6 * K ^ 4 + 5) * ((T + 1) * X) := by
            ring
          rw [this]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)) (by omega)
      _ = (Z * (C * (2 * K ^ 2 + 6 * K ^ 4 + 5) + 2) + 1) * (T + 1) * X := by ring

end chain


/-!
# The network of a graph: vertices, edge nodes, and two wires for each end of an edge
-/



open Finset

section base

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The wires: an edge, one of its two ends, one of two bits. -/
abbrev BV (n : ℕ) := (Fin n × Fin n) × Bool × Fin 2

/-- The nodes: the vertices and the pairs of vertices. -/
abbrev BN (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

/-- A colour in two bits. -/
def enc (c : Fin 3) (i : Fin 2) : Bool := c.val.testBit i.val

private theorem wm__gh_jkivilin_03198308_13 : True := trivial

theorem enc_inj : ∀ c c' : Fin 3, enc c 0 = enc c' 0 → enc c 1 = enc c' 1 → c = c' := by decide

/-- The vertex at the end of a wire. -/
def bEnd (e : BV n) : Fin n := if e.2.1 = true then e.1.2 else e.1.1

def bS (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (BV n) :=
  univ.filter (fun e => e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2)

/-- A vertex has a colour, which all its wires hold; an edge node tests that its two ends differ. -/
def bF (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Fin n × Fin 3 → A) : BN n → (BV n → Bool) → A
  | Sum.inl v, z => ∑ c : Fin 3, X (v, c) *
      ∏ e ∈ (bS G).filter (fun e => bEnd e = v), (if z e = enc c e.2.2 then 1 else 0)
  | Sum.inr uv, z => if uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 then
      (if z (uv, false, 0) = z (uv, true, 0) ∧ z (uv, false, 1) = z (uv, true, 1) then 0 else 1) else 1

def baseNet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Fin n × Fin 3 → A) : Net (BV n) (BN n) A where
  S := bS G
  p := fun e => Sum.inl (bEnd e)
  q := fun e => Sum.inr e.1
  F := bF G X
  ne := fun e _ => by simp
  loc := by
    rintro (v | uv) z z' h
    · show ∑ c : Fin 3, X (v, c) * ∏ e ∈ (bS G).filter (fun e => bEnd e = v),
          (if z e = enc c e.2.2 then (1 : A) else 0) =
        ∑ c : Fin 3, X (v, c) * ∏ e ∈ (bS G).filter (fun e => bEnd e = v),
          (if z' e = enc c e.2.2 then (1 : A) else 0)
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun e he => ?_
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
      rw [h e he1 (Or.inl (by rw [he2]))]
    · show (if uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 then
          (if z (uv, false, 0) = z (uv, true, 0) ∧ z (uv, false, 1) = z (uv, true, 1) then (0 : A) else 1)
          else 1) =
        (if uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 then
          (if z' (uv, false, 0) = z' (uv, true, 0) ∧ z' (uv, false, 1) = z' (uv, true, 1) then (0 : A) else 1)
          else 1)
      by_cases ha : uv.1 < uv.2 ∧ G.Adj uv.1 uv.2
      · have hm : ∀ (s : Bool) (i : Fin 2), z (uv, s, i) = z' (uv, s, i) := fun s i =>
          h (uv, s, i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩) (Or.inr rfl)
        rw [hm, hm, hm, hm]
      · rw [if_neg ha, if_neg ha]

/-- The wires of a colouring. -/
def zf (f : Fin n → Fin 3) : BV n → Bool := fun e => enc (f (bEnd e)) e.2.2

theorem edge_factor (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Fin n × Fin 3 → A)
    (f : Fin n → Fin 3) (uv : Fin n × Fin n) :
    bF G X (Sum.inr uv) (res (bS G) (zf f)) =
      if ¬ (uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ f uv.1 = f uv.2) then 1 else 0 := by
  show (if uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 then
      (if res (bS G) (zf f) (uv, false, 0) = res (bS G) (zf f) (uv, true, 0) ∧
        res (bS G) (zf f) (uv, false, 1) = res (bS G) (zf f) (uv, true, 1) then (0 : A) else 1) else 1) = _
  by_cases ha : uv.1 < uv.2 ∧ G.Adj uv.1 uv.2
  · have hm : ∀ (s : Bool) (i : Fin 2), (uv, s, i) ∈ bS G := fun s i =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    rw [if_pos ha, res_apply_of_mem _ (hm _ _), res_apply_of_mem _ (hm _ _), res_apply_of_mem _ (hm _ _),
      res_apply_of_mem _ (hm _ _)]
    have e0 : ∀ i : Fin 2, zf f (uv, false, i) = enc (f uv.1) i := fun i => by simp [zf, bEnd]
    have e1 : ∀ i : Fin 2, zf f (uv, true, i) = enc (f uv.2) i := fun i => by simp [zf, bEnd]
    rw [e0, e0, e1, e1]
    by_cases hf : f uv.1 = f uv.2
    · rw [if_pos ⟨by rw [hf], by rw [hf]⟩, if_neg (not_not.2 ⟨ha.1, ha.2, hf⟩)]
    · rw [if_neg (fun h => hf (enc_inj _ _ h.1 h.2)), if_pos (fun h => hf h.2.2)]
  · rw [if_neg ha, if_pos (fun h => ha ⟨h.1, h.2.1⟩)]

theorem proper_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin 3) :
    (∀ uv : Fin n × Fin n, ¬ (uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ f uv.1 = f uv.2)) ↔
      ∀ u v, G.Adj u v → f u ≠ f v := by
  constructor
  · intro h u v hadj hf
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact h (u, v) ⟨hlt, hadj, hf⟩
    · exact G.ne_of_adj hadj heq
    · exact h (v, u) ⟨hgt, hadj.symm, hf.symm⟩
  · rintro h ⟨u, v⟩ ⟨-, hadj, hf⟩
    exact h u v hadj hf

/-- **The value of the network of a graph** is the sum over its proper colourings. -/
theorem base_val (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Fin n × Fin 3 → A) :
    (baseNet G X).val =
      ∑ f : Fin n → Fin 3, (if ∀ u v, G.Adj u v → f u ≠ f v then ∏ v, X (v, f v) else 0) := by
  classical
  show ∑ z ∈ cube (bS G), ∏ s : BN n, bF G X s z = _
  have h1 : ∀ z ∈ cube (bS G), ∏ s : BN n, bF G X s z =
      ∑ f : Fin n → Fin 3, ((∏ v, X (v, f v)) * (if z = res (bS G) (zf f) then 1 else 0)) *
        ∏ uv : Fin n × Fin n, bF G X (Sum.inr uv) z := by
    intro z hz
    rw [Fintype.prod_sum_type, ← Finset.sum_mul]
    congr 1
    show ∏ v : Fin n, ∑ c : Fin 3, X (v, c) *
        ∏ e ∈ (bS G).filter (fun e => bEnd e = v), (if z e = enc c e.2.2 then (1 : A) else 0) = _
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have h2 : ∀ v : Fin n, ∏ e ∈ (bS G).filter (fun e => bEnd e = v),
        (if z e = enc (f v) e.2.2 then (1 : A) else 0) =
        ∏ e ∈ (bS G).filter (fun e => bEnd e = v), (if z e = zf f e then (1 : A) else 0) := by
      intro v
      refine Finset.prod_congr rfl fun e he => ?_
      have : bEnd e = v := (Finset.mem_filter.1 he).2
      simp only [zf, this]
    simp_rw [h2]
    rw [Finset.prod_fiberwise_of_maps_to (fun e _ => Finset.mem_univ (bEnd e)), Finset.prod_ite_zero,
      Finset.prod_const_one]
    congr 1
    apply propext
    constructor
    · intro h
      funext e
      by_cases he : e ∈ bS G
      · rw [res_apply_of_mem _ he]; exact h e he
      · rw [res_apply_of_not_mem _ he]; exact mem_cube.1 hz e he
    · intro h e he
      rw [h, res_apply_of_mem _ he]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h3 : ∀ z : BV n → Bool, ((∏ v, X (v, f v)) * (if z = res (bS G) (zf f) then 1 else 0)) *
      ∏ uv : Fin n × Fin n, bF G X (Sum.inr uv) z =
      if z = res (bS G) (zf f) then (∏ v, X (v, f v)) * ∏ uv : Fin n × Fin n, bF G X (Sum.inr uv) z
        else 0 := by
    intro z
    split_ifs <;> simp
  simp_rw [h3]
  rw [Finset.sum_ite_eq' (cube (bS G)) (res (bS G) (zf f)), if_pos (res_mem_cube _ _)]
  simp_rw [edge_factor]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  simp only [Finset.mem_univ, forall_true_left]
  by_cases hp : ∀ u v, G.Adj u v → f u ≠ f v
  · rw [if_pos hp, if_pos ((proper_iff G f).2 hp), mul_one]
  · rw [if_neg hp, if_neg (fun h => hp ((proper_iff G f).1 h)), mul_zero]

end base


/-!
# Placing the nodes of the network of a graph into blocks
-/



open Finset

section place

variable {n : ℕ} {K : ℕ}

/-- The block of a vertex. -/
def blkV (hK : 0 < K) (v : Fin n) : Fin K := ⟨v.val % K, Nat.mod_lt _ hK⟩

/-- The other end of the edge of a wire. -/
def bOther (e : BV n) : Fin n := if e.2.1 = true then e.1.1 else e.1.2

/-- A vertex of degree at most `D` has at most `2 D` wires. -/
theorem vars_at (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (v : Fin n) : ((bS G).filter (fun e => bEnd e = v)).card ≤ 2 * D := by
  have h := Finset.card_le_card_of_injOn (s := (bS G).filter (fun e => bEnd e = v))
    (t := G.neighborFinset v ×ˢ (univ : Finset (Fin 2))) (fun e => (bOther e, e.2.2)) (by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      obtain ⟨-, hlt, hadj⟩ := Finset.mem_filter.1 he1
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
      rw [SimpleGraph.mem_neighborFinset]
      show G.Adj v (bOther e)
      unfold bEnd at he2
      unfold bOther
      by_cases hs : e.2.1 = true
      · rw [if_pos hs] at he2 ⊢
        rw [← he2]; exact hadj.symm
      · rw [if_neg hs] at he2 ⊢
        rw [← he2]; exact hadj) (by
      intro e he e' he' heq
      obtain ⟨he1, he2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      obtain ⟨he1', he2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he')
      obtain ⟨-, hlt, -⟩ := Finset.mem_filter.1 he1
      obtain ⟨-, hlt', -⟩ := Finset.mem_filter.1 he1'
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      obtain ⟨⟨u, w⟩, s, i⟩ := e
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_14
      obtain ⟨⟨u', w'⟩, s', i'⟩ := e'
      simp only [bEnd, bOther] at he2 he2' h1 h2 hlt hlt'
      subst h2
      cases s <;> cases s' <;> simp at he2 he2' h1 <;> subst he2 <;> subst he2' <;> subst h1
      · rfl
      · omega
      · omega
      · rfl)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at h
  have := hD v
  omega

private theorem wm__gh_jkivilin_03198308_14 : True := trivial

theorem blk_card (hK : 0 < K) (k : Fin K) :
    (univ.filter (fun v : Fin n => blkV hK v = k)).card ≤ n / K + 1 := by
  have h := Finset.card_le_card_of_injOn (s := univ.filter (fun v : Fin n => blkV hK v = k))
    (t := Finset.range (n / K + 1)) (fun v => v.val / K) (by
      intro v _
      refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
      show v.val / K < n / K + 1
      have := Nat.div_le_div_right (c := K) (le_of_lt v.isLt)
      omega) (by
      intro v hv v' hv' heq
      have h1 := congrArg Fin.val (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      have h2 := congrArg Fin.val (Finset.mem_filter.1 (Finset.mem_coe.1 hv')).2
      simp only [blkV] at h1 h2
      apply Fin.ext
      have e1 := Nat.div_add_mod v.val K
      have e2 := Nat.div_add_mod v'.val K
      simp only at heq
      rw [heq, h1] at e1
      rw [h2] at e2
      omega)
  rwa [Finset.card_range] at h

/-- The wires with their end in a block. -/
theorem row_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (hK : 0 < K) (a : Fin K) :
    ((bS G).filter (fun e => blkV hK (bEnd e) = a)).card ≤ 2 * D * (n / K + 1) := by
  have hsub : (bS G).filter (fun e => blkV hK (bEnd e) = a) ⊆
      (univ.filter (fun v : Fin n => blkV hK v = a)).biUnion (fun v => (bS G).filter (fun e => bEnd e = v)) := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    exact Finset.mem_biUnion.2 ⟨bEnd e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩,
      Finset.mem_filter.2 ⟨h1, rfl⟩⟩
  calc ((bS G).filter (fun e => blkV hK (bEnd e) = a)).card
      ≤ ∑ v ∈ univ.filter (fun v : Fin n => blkV hK v = a), ((bS G).filter (fun e => bEnd e = v)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ univ.filter (fun v : Fin n => blkV hK v = a), 2 * D :=
        Finset.sum_le_sum fun v _ => vars_at G hD v
    _ = (univ.filter (fun v : Fin n => blkV hK v = a)).card * (2 * D) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n / K + 1) * (2 * D) := Nat.mul_le_mul_right _ (blk_card hK a)
    _ = 2 * D * (n / K + 1) := by ring

theorem bS_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) :
    (bS G).card ≤ 2 * D * n := by
  have hsub : bS G ⊆ (univ : Finset (Fin n)).biUnion (fun v => (bS G).filter (fun e => bEnd e = v)) := by
    intro e he
    exact Finset.mem_biUnion.2 ⟨bEnd e, Finset.mem_univ _, Finset.mem_filter.2 ⟨he, rfl⟩⟩
  calc (bS G).card ≤ ∑ v : Fin n, ((bS G).filter (fun e => bEnd e = v)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ _v : Fin n, 2 * D := Finset.sum_le_sum fun v _ => vars_at G hD v
    _ = 2 * D * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- The wires of the edges in `Q` from the block `a` to the block `b`. -/
def Lset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hK : 0 < K) (Q : Finset (Fin n × Fin n))
    (pl : Fin n × Fin n → Fin K) (a b : Fin K) : Finset (BV n) :=
  (bS G).filter (fun e => e.1 ∈ Q ∧ blkV hK (bEnd e) = a ∧ pl e.1 = b)

theorem edge_vars (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : Fin n × Fin n) :
    ((bS G).filter (fun e => e.1 = ε)).card ≤ 4 := by
  have h := Finset.card_le_card_of_injOn (s := (bS G).filter (fun e => e.1 = ε))
    (t := (univ : Finset (Bool × Fin 2))) (fun e => e.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      intro e he e' he' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2
      exact Prod.ext (h1.trans h2.symm) heq)
  simpa using h

/-- **Placement** (Lemma 9). The edge nodes can be put into blocks so that between any two blocks there
are at most `2 R / K + 4` wires, where `R` bounds the wires that end in one block. -/
theorem place (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (hK : 0 < K) : ∀ Q : Finset (Fin n × Fin n), ∃ pl : Fin n × Fin n → Fin K, ∀ a b,
      (Lset G hK Q pl a b).card ≤ 2 * (2 * D * (n / K + 1)) / K + 4 := by
  classical
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⟨0, hK⟩, fun a b => ?_⟩
    have : Lset G hK ∅ (fun _ => ⟨0, hK⟩) a b = ∅ := by
      unfold Lset
      rw [Finset.filter_eq_empty_iff]
      intro e _ h
      exact absurd h.1 (Finset.notMem_empty _)
    rw [this]
    simp
  | insert ε Q hε ih =>
    obtain ⟨pl, hpl⟩ := ih
    -- the best block for the new edge node
    obtain ⟨bs, -, hbs⟩ := Finset.exists_min_image (univ : Finset (Fin K))
      (fun b => (Lset G hK Q pl (blkV hK ε.1) b).card + (Lset G hK Q pl (blkV hK ε.2) b).card)
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hrow : ∀ a : Fin K, ∑ b, (Lset G hK Q pl a b).card ≤ 2 * D * (n / K + 1) := by
      intro a
      have h1 : ∑ b : Fin K, (Lset G hK Q pl a b).card =
          ((bS G).filter (fun e => e.1 ∈ Q ∧ blkV hK (bEnd e) = a)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun e : BV n => pl e.1)
          (t := (univ : Finset (Fin K))) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold Lset
        rw [Finset.filter_filter]
        congr 1
        ext e
        simp only [Finset.mem_filter, and_assoc]
      rw [h1]
      refine le_trans (Finset.card_le_card ?_) (row_bound G hD hK a)
      intro e he
      obtain ⟨h2, -, h3⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨h2, h3⟩
    have hbest : (Lset G hK Q pl (blkV hK ε.1) bs).card + (Lset G hK Q pl (blkV hK ε.2) bs).card ≤
        2 * (2 * D * (n / K + 1)) / K := by
      rw [Nat.le_div_iff_mul_le hK]
      have h1 := Finset.sum_le_sum (fun b (hb : b ∈ (univ : Finset (Fin K))) => hbs b hb)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib] at h1
      have := hrow (blkV hK ε.1)
      have := hrow (blkV hK ε.2)
      rw [mul_comm]
      omega
    refine ⟨Function.update pl ε bs, fun a b => ?_⟩
    have hsub : Lset G hK (insert ε Q) (Function.update pl ε bs) a b ⊆
        Lset G hK Q pl a b ∪ (if b = bs ∧ (a = blkV hK ε.1 ∨ a = blkV hK ε.2) then
          (bS G).filter (fun e => e.1 = ε) else ∅) := by
      intro e he
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 he
      by_cases hee : e.1 = ε
      · refine Finset.mem_union_right _ ?_
        rw [hee, Function.update_self] at h4
        have ha : a = blkV hK ε.1 ∨ a = blkV hK ε.2 := by
          rw [← h3]
          unfold bEnd
          split_ifs
          · right; rw [hee]
          · left; rw [hee]
        rw [if_pos ⟨h4.symm, ha⟩]
        exact Finset.mem_filter.2 ⟨h1, hee⟩
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, ?_, h3, ?_⟩)
        · rcases Finset.mem_insert.1 h2 with h | h
          · exact absurd h hee
          · exact h
        · rw [Function.update_of_ne hee] at h4
          exact h4
    refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
    by_cases hc : b = bs ∧ (a = blkV hK ε.1 ∨ a = blkV hK ε.2)
    · rw [if_pos hc]
      have h4 := edge_vars G ε
      have h5 : (Lset G hK Q pl a b).card ≤ 2 * (2 * D * (n / K + 1)) / K := by
        rw [hc.1]
        rcases hc.2 with h | h <;> rw [h] <;> omega
      omega
    · rw [if_neg hc, Finset.card_empty, add_zero]
      exact le_trans (hpl a b) (by omega)

end place


/-!
# The network on the blocks: its value, the cost of its nodes, its potential
-/



open Finset

section block

variable {n : ℕ} {K : ℕ} {A : Type*} [CommRing A]

/-- The block of a node of the network of a graph. -/
def blk (hK : 0 < K) (pl : Fin n × Fin n → Fin K) : BN n → Fin K
  | Sum.inl v => blkV hK v
  | Sum.inr uv => pl uv

theorem base_cost (cm : CostModel A) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Fin n × Fin 3 → A) (hX : ∀ v c, cm.Cost (X (v, c)) 1) (s : BN n) (z : BV n → Bool) :
    cm.Cost ((baseNet G X).F s z) 16 := by
  rcases s with v | uv
  · show cm.Cost (∑ c : Fin 3, X (v, c) *
      ∏ e ∈ (bS G).filter (fun e => bEnd e = v), (if z e = enc c e.2.2 then (1 : A) else 0)) 16
    have hterm : ∀ c ∈ (univ : Finset (Fin 3)), cm.Cost (X (v, c) *
        ∏ e ∈ (bS G).filter (fun e => bEnd e = v), (if z e = enc c e.2.2 then (1 : A) else 0)) 3 := by
      intro c _
      refine cm.mul (hX v c) (cm.const (cm.K.prod_mem fun e _ => ?_))
      split_ifs
      · exact cm.K.one_mem
      · exact cm.K.zero_mem
    exact cm.mono (cm.sum univ _ (fun _ => 3) hterm) (by simp)
  · show cm.Cost (if uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 then
      (if z (uv, false, 0) = z (uv, true, 0) ∧ z (uv, false, 1) = z (uv, true, 1) then (0 : A) else 1)
      else 1) 16
    refine cm.mono (cm.const ?_) (by norm_num)
    split_ifs
    · exact cm.K.zero_mem
    · exact cm.K.one_mem
    · exact cm.K.one_mem

theorem k2M (D : ℕ) (hK : 0 < K) (hn : K ^ 2 ≤ n) :
    K ^ 2 * (2 * (2 * D * (n / K + 1)) / K + 4) ≤ (8 * D + 4) * n := by
  have h1 : K * (2 * (2 * D * (n / K + 1)) / K) ≤ 2 * (2 * D * (n / K + 1)) := Nat.mul_div_le _ _
  have h2 : K * (n / K) ≤ n := Nat.mul_div_le _ _
  have h3 : K ≤ K ^ 2 := by
    calc K = K * 1 := (Nat.mul_one K).symm
      _ ≤ K * K := Nat.mul_le_mul_left _ hK
      _ = K ^ 2 := by ring
  have h4 : K * (2 * (2 * D * (n / K + 1))) = 4 * D * (K * (n / K)) + 4 * D * K := by ring
  have h5 : K * (2 * (2 * D * (n / K + 1))) ≤ 4 * D * n + 4 * D * n := by
    rw [h4]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ (le_trans h3 hn))
  calc K ^ 2 * (2 * (2 * D * (n / K + 1)) / K + 4)
      = K * (K * (2 * (2 * D * (n / K + 1)) / K)) + 4 * K ^ 2 := by ring
    _ ≤ K * (2 * (2 * D * (n / K + 1))) + 4 * n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ hn)
    _ ≤ (4 * D * n + 4 * D * n) + 4 * n := Nat.add_le_add_right h5 _
    _ = (8 * D + 4) * n := by ring

/-- **The first network.** For a graph of degree at most `D` on `n ≥ K ^ 2` vertices: a network on `K`
blocks whose value is the colouring sum, with squared potential at most `(10 D n) ^ 2` and node functions
of cost `2 ^ (2 D (n / K + 1))` times a polynomial. -/
theorem block_net (cm : CostModel A) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (hD1 : 1 ≤ D) (hK : 0 < K) (hn : K ^ 2 ≤ n) (X : Fin n × Fin 3 → A)
    (hX : ∀ v c, cm.Cost (X (v, c)) 1) :
    ∃ N0 : Net (BV n) (Fin K) A,
      N0.val = ∑ f : Fin n → Fin 3, (if ∀ u v, G.Adj u v → f u ≠ f v then ∏ v, X (v, f v) else 0) ∧
      (∀ k x, cm.Cost (N0.F k x) (2 ^ (2 * D * (n / K + 1)) * (18 * (n + n * n) + 3) + 1)) ∧
      N0.P * 1 ^ 2 ≤ (10 * D * n) ^ 2 := by
  classical
  obtain ⟨pl, hpl⟩ := place G hD hK (univ : Finset (Fin n × Fin n))
  refine ⟨(baseNet G X).merge (blk hK pl), ?_, ?_, ?_⟩
  · rw [Net.merge_val, base_val]
  · intro k x
    have h := Net.merge_cost cm (baseNet G X) (blk hK pl) (fun _ => 16) (base_cost cm G X hX) k x
    refine cm.mono h ?_
    have h1 : ((baseNet G X).S.filter (fun e => blk hK pl ((baseNet G X).p e) = k ∧
        blk hK pl ((baseNet G X).q e) = k)).card ≤ 2 * D * (n / K + 1) := by
      refine le_trans (Finset.card_le_card ?_) (row_bound G hD hK k)
      intro e he
      obtain ⟨h2, h3, -⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨h2, h3⟩
    have h2 : ∑ s ∈ univ.filter (fun s : BN n => blk hK pl s = k), (16 + 2) ≤ 18 * (n + n * n) := by
      rw [Finset.sum_const, smul_eq_mul]
      have : (univ.filter (fun s : BN n => blk hK pl s = k)).card ≤ n + n * n := by
        refine le_trans (Finset.card_le_univ _) (le_of_eq ?_)
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_15
        simp [Fintype.card_sum, Fintype.card_prod]
      omega
    have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h1
    exact Nat.succ_le_succ (Nat.mul_le_mul h3 (by omega))
  · -- the potential
    have hw : ∀ k k' : Fin K, ((baseNet G X).merge (blk hK pl)).w k k' ≤
        2 * (2 * (2 * D * (n / K + 1)) / K + 4) := by
      intro k k'
      by_cases hkk : k = k'
      · subst hkk
        rw [Net.w_self]
        exact Nat.zero_le _
      · unfold Net.w
        rw [Net.merge_W _ _ _ _ hkk]
        have hsub : (baseNet G X).S.filter (fun e =>
            (blk hK pl ((baseNet G X).p e) = k ∧ blk hK pl ((baseNet G X).q e) = k') ∨
            (blk hK pl ((baseNet G X).p e) = k' ∧ blk hK pl ((baseNet G X).q e) = k)) ⊆
            Lset G hK univ pl k k' ∪ Lset G hK univ pl k' k := by
          intro e he
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
          rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, Finset.mem_univ _, h3, h4⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, Finset.mem_univ _, h3, h4⟩)
        have := Finset.card_le_card hsub
        have := Finset.card_union_le (Lset G hK univ pl k k') (Lset G hK univ pl k' k)
        have := hpl k k'
        have := hpl k' k
        omega
    have hfib : ∑ k : Fin K, ∑ k' : Fin K, ((bS G).filter (fun e => blkV hK (bEnd e) = k ∧ pl e.1 = k')).card =
        (bS G).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : BV n => blkV hK (bEnd e))
        (t := (univ : Finset (Fin K))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : BV n => pl e.1)
        (t := (univ : Finset (Fin K))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.filter_filter]
    have hsum : ∑ k : Fin K, ∑ k' : Fin K, ((baseNet G X).merge (blk hK pl)).w k k' ≤ 2 * (bS G).card := by
      have hterm : ∀ k k' : Fin K, ((baseNet G X).merge (blk hK pl)).w k k' ≤
          ((bS G).filter (fun e => blkV hK (bEnd e) = k ∧ pl e.1 = k')).card +
          ((bS G).filter (fun e => blkV hK (bEnd e) = k' ∧ pl e.1 = k)).card := by
        intro k k'
        by_cases hkk : k = k'
        · subst hkk
          rw [Net.w_self]
          exact Nat.zero_le _
        · unfold Net.w
          rw [Net.merge_W _ _ _ _ hkk]
          refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
          intro e he
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
          rcases h2 with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2⟩)
      have h1 := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin K))) =>
        Finset.sum_le_sum (fun k' (_ : k' ∈ (univ : Finset (Fin K))) => hterm k k'))
      simp only [Finset.sum_add_distrib] at h1
      have h2 : ∑ k : Fin K, ∑ k' : Fin K, ((bS G).filter (fun e => blkV hK (bEnd e) = k' ∧ pl e.1 = k)).card =
          ∑ k : Fin K, ∑ k' : Fin K, ((bS G).filter (fun e => blkV hK (bEnd e) = k ∧ pl e.1 = k')).card :=
        Finset.sum_comm
      rw [h2, hfib] at h1
      omega
    have hQ : ((baseNet G X).merge (blk hK pl)).Q ≤
        2 * (2 * (2 * D * (n / K + 1)) / K + 4) * (2 * (bS G).card) := by
      unfold Net.Q
      have h1 : ∑ k : Fin K, ∑ k' : Fin K, ((baseNet G X).merge (blk hK pl)).w k k' ^ 2 ≤
          ∑ k : Fin K, ∑ k' : Fin K, 2 * (2 * (2 * D * (n / K + 1)) / K + 4) *
            ((baseNet G X).merge (blk hK pl)).w k k' := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => ?_
        rw [sq]
        exact Nat.mul_le_mul_right _ (hw k k')
      simp only [← Finset.mul_sum] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ hsum)
    have hS := bS_card G hD
    have hkm := k2M (K := K) (n := n) D hK hn
    unfold Net.P
    rw [Fintype.card_fin, one_pow, mul_one]
    generalize 2 * (2 * D * (n / K + 1)) / K + 4 = M at hQ hkm
    calc K ^ 2 * ((baseNet G X).merge (blk hK pl)).Q ≤ K ^ 2 * (2 * M * (2 * (bS G).card)) :=
          Nat.mul_le_mul_left _ hQ
      _ ≤ K ^ 2 * (2 * M * (2 * (2 * D * n))) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS))
      _ = (K ^ 2 * M) * (8 * D * n) := by ring
      _ ≤ ((8 * D + 4) * n) * (8 * D * n) := Nat.mul_le_mul_right _ hkm
      _ ≤ (10 * D * n) ^ 2 := by nlinarith [Nat.mul_le_mul hD1 hD1, Nat.zero_le (n * n), Nat.mul_le_mul_left (n * n) (Nat.mul_le_mul hD1 (le_refl D))]

end block


/-!
# The cost of the colouring sum
-/



open Finset

section final

/-- The sum over the proper colourings `f` of the product of the `X (v, f v)`. -/
def colSum {n : ℕ} {B : Type*} [CommRing B] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Fin n × Fin 3 → B) : B :=
  ∑ f : Fin n → Fin 3, (if ∀ u v, G.Adj u v → f u ≠ f v then ∏ v, X (v, f v) else 0)

private theorem wm__gh_jkivilin_03198308_15 : True := trivial

theorem bern (l : ℕ) : 24 ^ l * (24 + l) ≤ 24 * 25 ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 : (24 : ℕ) ^ (l + 1) = 24 * 24 ^ l := pow_succ' 24 l
    have h2 : (25 : ℕ) ^ (l + 1) = 25 * 25 ^ l := pow_succ' 25 l
    rw [h1, h2]
    nlinarith [ih, Nat.zero_le (24 ^ l * l), Nat.zero_le (24 ^ l)]

theorem col_brute {n : ℕ} {B : Type*} [CommRing B] (cm : CostModel B) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Fin n × Fin 3 → B) (hX : ∀ v c, cm.Cost (X (v, c)) 1) :
    cm.Cost (colSum G X) (3 ^ n * (3 * n + 3) + 1) := by
  have hterm : ∀ f ∈ (univ : Finset (Fin n → Fin 3)),
      cm.Cost (if ∀ u v, G.Adj u v → f u ≠ f v then ∏ v, X (v, f v) else 0) (3 * n + 1) := by
    intro f _
    split_ifs
    · refine cm.mono (cm.prod univ (fun v => X (v, f v)) (fun _ => 1) (fun v _ => hX v (f v))) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    · exact cm.mono (cm.const cm.K.zero_mem) (by omega)
  refine cm.mono (cm.sum univ _ (fun _ => 3 * n + 1) hterm) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

theorem final_arith (C D k K n e1 : ℕ) (hk : 1 ≤ k) (hK : 6 * D * k ≤ K) (hK0 : 0 < K)
    (he1 : e1 ≤ n / (3 * k)) :
    C * ((2 ^ (2 * D * (n / K + 1)) * (18 * (n + n * n) + 3) + 1) + 1) * 2 ^ e1 ≤
      (C * 2 ^ (2 * D) * (41 * (36 * k ^ 2))) * 2 ^ (n / k) := by
  have h3k : 0 < 3 * k := by omega
  have h6k : 0 < 6 * k := by omega
  -- the exponent of the first node functions
  have he2 : 2 * D * (n / K + 1) ≤ n / (3 * k) + 2 * D := by
    have : 2 * D * (n / K) ≤ n / (3 * k) := by
      rw [Nat.le_div_iff_mul_le h3k]
      calc 2 * D * (n / K) * (3 * k) = (n / K) * (6 * D * k) := by ring
        _ ≤ (n / K) * K := Nat.mul_le_mul_left _ hK
        _ ≤ n := Nat.div_mul_le_self n K
    calc 2 * D * (n / K + 1) = 2 * D * (n / K) + 2 * D := by ring
      _ ≤ n / (3 * k) + 2 * D := Nat.add_le_add_right this _
  -- the polynomial
  have hn1 : n + 1 ≤ 6 * k * 2 ^ (n / (6 * k)) := by
    have h1 : n / (6 * k) + 1 ≤ 2 ^ (n / (6 * k)) := Nat.lt_two_pow_self
    have h2 : n < 6 * k * (n / (6 * k) + 1) := Nat.lt_mul_div_succ n h6k
    calc n + 1 ≤ 6 * k * (n / (6 * k) + 1) := h2
      _ ≤ 6 * k * 2 ^ (n / (6 * k)) := Nat.mul_le_mul_left _ h1
  have hj : 2 * (n / (6 * k)) ≤ n / (3 * k) := by
    rw [Nat.le_div_iff_mul_le h3k]
    calc 2 * (n / (6 * k)) * (3 * k) = (n / (6 * k)) * (6 * k) := by ring
      _ ≤ n := Nat.div_mul_le_self n (6 * k)
  have hsq : (n + 1) ^ 2 ≤ 36 * k ^ 2 * 2 ^ (n / (3 * k)) := by
    calc (n + 1) ^ 2 ≤ (6 * k * 2 ^ (n / (6 * k))) ^ 2 := Nat.pow_le_pow_left hn1 2
      _ = 36 * k ^ 2 * 2 ^ (2 * (n / (6 * k))) := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n / (6 * k)) 2]; norm_num
      _ ≤ 36 * k ^ 2 * 2 ^ (n / (3 * k)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)
  have hpoly : 18 * (n + n * n) + 5 ≤ 41 * (n + 1) ^ 2 := by nlinarith
  have h3a : n / (3 * k) + n / (3 * k) + n / (3 * k) ≤ n / k := by
    have : n / (3 * k) = n / k / 3 := by rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [this]
    omega
  have hp1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) he2
  have hp2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) he1
  have hp3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h3a
  rw [pow_add] at hp1
  rw [pow_add, pow_add] at hp3
  have hY1 : 1 ≤ 2 ^ (2 * D * (n / K + 1)) := Nat.one_le_two_pow
  generalize 2 ^ (2 * D * (n / K + 1)) = Y at hp1 hY1 ⊢
  generalize 2 ^ e1 = Z at hp2 ⊢
  generalize 2 ^ (n / (3 * k)) = W at hp1 hp2 hp3 hsq
  generalize 2 ^ (n / k) = V at hp3 ⊢
  generalize 2 ^ (2 * D) = U at hp1 ⊢
  have s1 : Y * (18 * (n + n * n) + 3) + 1 + 1 ≤ Y * (18 * (n + n * n) + 5) := by nlinarith
  have s2 : Y * (18 * (n + n * n) + 5) ≤ (W * U) * (41 * (36 * k ^ 2 * W)) :=
    Nat.mul_le_mul hp1 (le_trans hpoly (Nat.mul_le_mul_left _ hsq))
  calc C * (Y * (18 * (n + n * n) + 3) + 1 + 1) * Z
      ≤ C * ((W * U) * (41 * (36 * k ^ 2 * W))) * W :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans s1 s2)) hp2
    _ = (C * U * (41 * (36 * k ^ 2))) * (W * W * W) := by ring
    _ ≤ (C * U * (41 * (36 * k ^ 2))) * V := Nat.mul_le_mul_left _ hp3

/-- **T0 as a statement about cost.** For degree at most `D` and every `k ≥ 1` there is a constant `C`:
in every commutative ring with `1/2` and every cost model, the colouring sum of a graph on `n` vertices
costs at most `C 2 ^ (n / k)`. -/
theorem T0_cost (D k : ℕ) (hD1 : 1 ≤ D) (hk : 1 ≤ k) : ∃ C : ℕ, ∀ (B : Type*) [CommRing B]
    [Invertible (2 : B)] (cm : CostModel B), (⅟2 : B) ∈ cm.K → ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ D) → ∀ X : Fin n × Fin 3 → B,
    (∀ v c, cm.Cost (X (v, c)) 1) → cm.Cost (colSum G X) (C * 2 ^ (n / k)) := by
  obtain ⟨C, hC⟩ := chain (24 * (120 * D * k))
  generalize hl : 24 * (120 * D * k) = l at hC
  have h25 : 120 * D * k * 24 ^ l ≤ 25 ^ l := by
    have := bern l
    have h1 : 24 ^ l * l ≤ 24 * 25 ^ l := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) this
    rw [← hl] at h1 ⊢
    have h2 : 24 * (24 ^ (24 * (120 * D * k)) * (120 * D * k)) ≤ 24 * 25 ^ (24 * (120 * D * k)) := by
      calc 24 * (24 ^ (24 * (120 * D * k)) * (120 * D * k))
          = 24 ^ (24 * (120 * D * k)) * (24 * (120 * D * k)) := by ring
        _ ≤ 24 * 25 ^ (24 * (120 * D * k)) := h1
    have h3 := Nat.le_of_mul_le_mul_left h2 (by norm_num)
    calc 120 * D * k * 24 ^ (24 * (120 * D * k)) = 24 ^ (24 * (120 * D * k)) * (120 * D * k) := by ring
      _ ≤ 25 ^ (24 * (120 * D * k)) := h3
  have hKl : 6 * D * k ≤ 2 ^ 2 ^ l := by
    have h1 : l < 2 ^ l := Nat.lt_two_pow_self
    have h2 : 2 ^ l < 2 ^ 2 ^ l := Nat.lt_two_pow_self
    have h3 : 6 * D * k ≤ l := by rw [← hl]; nlinarith [Nat.zero_le (D * k)]
    omega
  generalize hK : 2 ^ 2 ^ l = K at hC hKl
  have hK0 : 0 < K := by rw [← hK]; positivity
  refine ⟨C * 2 ^ (2 * D) * (41 * (36 * k ^ 2)) + (3 ^ K ^ 2 * (3 * K ^ 2 + 3) + 1), ?_⟩
  intro B _ _ cm h2 n G _ hD X hX
  by_cases hn : K ^ 2 ≤ n
  · obtain ⟨N0, hval, hcost, hP⟩ := block_net cm G hD hD1 hK0 hn X hX
    have h := hC B cm h2 (Fin K) (BV n) N0 _ (10 * D * n) 1 (by rw [Fintype.card_fin]) hcost hP
      (by norm_num)
    rw [hval] at h
    refine cm.mono h ?_
    have he1 : Am l * (10 * D * n) / (1 * 50 ^ l) ≤ n / (3 * k) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : Am l * (10 * D * n) / (1 * 50 ^ l) * (1 * 50 ^ l) ≤ Am l * (10 * D * n) :=
        Nat.div_mul_le_self _ _
      have h2 := Am_le l
      have e50 : (50 : ℕ) ^ l = 2 ^ l * 25 ^ l := by rw [← mul_pow]; norm_num
      have e48 : (48 : ℕ) ^ l = 2 ^ l * 24 ^ l := by rw [← mul_pow]; norm_num
      have h3 : Am l * (10 * D * (3 * k)) ≤ 50 ^ l := by
        calc Am l * (10 * D * (3 * k)) ≤ (4 * 48 ^ l) * (10 * D * (3 * k)) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ l * (120 * D * k * 24 ^ l) := by rw [e48]; ring
          _ ≤ 2 ^ l * 25 ^ l := Nat.mul_le_mul_left _ h25
          _ = 50 ^ l := e50.symm
      have h4 : (Am l * (10 * D * n) / (1 * 50 ^ l) * (3 * k)) * 50 ^ l ≤ n * 50 ^ l := by
        calc (Am l * (10 * D * n) / (1 * 50 ^ l) * (3 * k)) * 50 ^ l
            = (Am l * (10 * D * n) / (1 * 50 ^ l) * (1 * 50 ^ l)) * (3 * k) := by ring
          _ ≤ (Am l * (10 * D * n)) * (3 * k) := Nat.mul_le_mul_right _ h1
          _ = n * (Am l * (10 * D * (3 * k))) := by ring
          _ ≤ n * 50 ^ l := Nat.mul_le_mul_left _ h3
      exact Nat.le_of_mul_le_mul_right h4 (by positivity)
    have hfin := final_arith C D k K n _ hk hKl hK0 he1
    refine le_trans hfin ?_
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hb := col_brute cm G X hX
    refine cm.mono hb ?_
    have hn' : n ≤ K ^ 2 := by omega
    have h1 : 3 ^ n * (3 * n + 3) + 1 ≤ 3 ^ K ^ 2 * (3 * K ^ 2 + 3) + 1 :=
      Nat.succ_le_succ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hn') (by omega))
    have h3 : 1 ≤ 2 ^ (n / k) := Nat.one_le_two_pow
    calc 3 ^ n * (3 * n + 3) + 1 ≤ 3 ^ K ^ 2 * (3 * K ^ 2 + 3) + 1 := h1
      _ ≤ (C * 2 ^ (2 * D) * (41 * (36 * k ^ 2)) + (3 ^ K ^ 2 * (3 * K ^ 2 + 3) + 1)) * 1 := by
          rw [mul_one]; exact Nat.le_add_left _ _
      _ ≤ (C * 2 ^ (2 * D) * (41 * (36 * k ^ 2)) + (3 ^ K ^ 2 * (3 * K ^ 2 + 3) + 1)) * 2 ^ (n / k) :=
          Nat.mul_le_mul_left _ h3
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_16

end final


/-!
# Formulas, and the statement T0a
-/



open Finset

section formula

/-- Arithmetic formulas: variables, the constants `m / 2 ^ e`, sums and products. -/
inductive Formula (σ : Type) : Type
  | var : σ → Formula σ
  | const : ℤ → ℕ → Formula σ
  | add : Formula σ → Formula σ → Formula σ
  | mul : Formula σ → Formula σ → Formula σ

/-- The number of nodes of a formula. -/
def Formula.size {σ : Type} : Formula σ → ℕ
  | .var _ => 1
  | .const _ _ => 1
  | .add a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1

/-- The value of a formula in a commutative ring in which 2 is invertible. -/
def Formula.eval {σ : Type} {R : Type*} [CommRing R] [Invertible (2 : R)] (x : σ → R) : Formula σ → R
  | .var i => x i
  | .const m e => (m : R) * ⅟2 ^ e
  | .add a b => a.eval x + b.eval x
  | .mul a b => a.eval x * b.eval x

/-- A commutative ring in which 2 is invertible. -/
structure RH : Type 1 where
  R : Type
  [cr : CommRing R]
  [inv : Invertible (2 : R)]

attribute [instance] RH.cr RH.inv

/-- A value for every such ring and every choice of the variables in it. -/
abbrev UR (σ : Type) : Type 1 := ∀ r : RH, (σ → r.R) → r.R

private theorem wm__gh_jkivilin_03198308_16 : True := trivial

instance (σ : Type) : Invertible (2 : UR σ) where
  invOf := fun r _ => ⅟(2 : r.R)
  invOf_mul_self := by
    funext r x
    exact invOf_mul_self (2 : r.R)
  mul_invOf_self := by
    funext r x
    exact mul_invOf_self (2 : r.R)

theorem dyadic (σ : Type) (a : UR σ) (ha : a ∈ Subring.closure {(⅟2 : UR σ)}) :
    ∃ m : ℤ, ∃ e : ℕ, ∀ (r : RH) (x : σ → r.R), a r x = (m : r.R) * ⅟2 ^ e := by
  induction ha using Subring.closure_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨1, 1, fun r x => by
      show ⅟(2 : r.R) = _
      simp⟩
  | zero => exact ⟨0, 0, fun r x => by simp⟩
  | one => exact ⟨1, 0, fun r x => by simp⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨m, e, h⟩ := ihy
    obtain ⟨m', e', h'⟩ := ihz
    refine ⟨m * 2 ^ e' + m' * 2 ^ e, e + e', fun r x => ?_⟩
    have hj : ∀ j : ℕ, (2 : r.R) ^ j * ⅟2 ^ j = 1 := fun j => by rw [← mul_pow, mul_invOf_self, one_pow]
    show y r x + z r x = _
    rw [h, h']
    push_cast
    rw [pow_add]
    linear_combination (-(m : r.R) * ⅟2 ^ e) * hj e' + (-(m' : r.R) * ⅟2 ^ e') * hj e
  | neg y _ ih =>
    obtain ⟨m, e, h⟩ := ih
    refine ⟨-m, e, fun r x => ?_⟩
    show -(y r x) = _
    rw [h]
    push_cast
    ring
  | mul y z _ _ ihy ihz =>
    obtain ⟨m, e, h⟩ := ihy
    obtain ⟨m', e', h'⟩ := ihz
    refine ⟨m * m', e + e', fun r x => ?_⟩
    show y r x * z r x = _
    rw [h, h']
    push_cast
    rw [pow_add]
    ring

/-- The cost of an element of `UR σ`: the size of a formula for it. -/
noncomputable def fcm (σ : Type) : CostModel (UR σ) where
  K := Subring.closure {(⅟2 : UR σ)}
  Cost := fun F s => ∃ p : Formula σ, p.size ≤ s ∧ ∀ (r : RH) (x : σ → r.R), p.eval x = F r x
  mono := fun ⟨p, hp, he⟩ h => ⟨p, le_trans hp h, he⟩
  const := by
    intro a ha
    obtain ⟨m, e, h⟩ := dyadic σ a ha
    exact ⟨Formula.const m e, le_rfl, fun r x => (h r x).symm⟩
  add := by
    rintro a b s t ⟨p, hp, he⟩ ⟨q, hq, he'⟩
    refine ⟨Formula.add p q, Nat.succ_le_succ (Nat.add_le_add hp hq), fun r x => ?_⟩
    show p.eval x + q.eval x = a r x + b r x
    rw [he, he']
  mul := by
    rintro a b s t ⟨p, hp, he⟩ ⟨q, hq, he'⟩
    refine ⟨Formula.mul p q, Nat.succ_le_succ (Nat.add_le_add hp hq), fun r x => ?_⟩
    show p.eval x * q.eval x = a r x * b r x
    rw [he, he']

/-- **T0a.** For every degree bound `D` and every `k ≥ 1` there is a constant `C`: for every graph on `n`
vertices with all degrees at most `D` there is one arithmetic formula with at most `C 2 ^ (n / k)` nodes
(variables, constants `m / 2 ^ e`, sums, products) whose value, in every commutative ring in which 2 is
invertible, is the sum over the proper colourings `f` with three colours of the product of the
`x (v, f v)`. -/
theorem T0a (D k : ℕ) (hk : 1 ≤ k) : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ D) → ∃ p : Formula (Fin n × Fin 3), p.size ≤ C * 2 ^ (n / k) ∧
      ∀ (R : Type) [CommRing R] [Invertible (2 : R)] (x : Fin n × Fin 3 → R),
        p.eval x = ∑ f : Fin n → Fin 3, (if ∀ u v, G.Adj u v → f u ≠ f v then ∏ v, x (v, f v) else 0) := by
  obtain ⟨C, hC⟩ := T0_cost (D + 1) k (by omega) hk
  refine ⟨C, fun n G _ hD => ?_⟩
  obtain ⟨p, hp, he⟩ := hC (UR (Fin n × Fin 3)) (fcm _) (Subring.subset_closure rfl) n G
    (fun v => le_trans (hD v) (Nat.le_succ D)) (fun i r x => x i)
    (fun v c => ⟨Formula.var (v, c), le_rfl, fun r x => rfl⟩)
  refine ⟨p, hp, fun R _ _ x => ?_⟩
  rw [he ⟨R⟩ x]
  unfold colSum
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · rw [Finset.prod_apply, Finset.prod_apply]
  · rfl

end formula


/-!
# Boolean circuits without wire numbers
-/



open Finset
open PEqualNP.CircuitLowerBounds

section kit

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def crun (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem crun_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    crun (gs ++ [g]) w = crun gs w ++ [g.op.eval (g.inputs.map fun i => (crun gs w).getD i false)] := by
  simp [crun, List.foldl_append]

theorem crun_length (gs : List Gate) (w : List Bool) : (crun gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [crun]
  | append_singleton gs g ih => rw [crun_snoc]; simp [ih]; omega

def CAvail (B : Set GateOp) (n s : ℕ) (S : Set (BFn n)) : Prop :=
  ∃ gs : List Gate, gs.length ≤ s ∧ (∀ g ∈ gs, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧
    (∀ (j : ℕ) (h : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j) ∧
    ∀ f ∈ S, ∃ i < n + gs.length, ∀ x : Fin n → Bool, (crun gs (List.ofFn x)).getD i false = f x

variable {B : Set GateOp} {n s : ℕ} {S : Set (BFn n)}

theorem CAvail.weaken {s' : ℕ} {S' : Set (BFn n)} (h : CAvail B n s S) (hs : s ≤ s') (hS : S' ⊆ S) : CAvail B n s' S' := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  exact ⟨gs, h1.trans hs, h2, h3, fun f hf => h4 f (hS hf)⟩

theorem CAvail.inputs (B : Set GateOp) (n : ℕ) : CAvail B n 0 {f | ∃ i : Fin n, f = fun x => x i} := by
  refine ⟨[], le_rfl, by simp, by simp, ?_⟩
  rintro f ⟨i, rfl⟩
  exact ⟨i, by simp, fun x => by simp [crun, List.getD_eq_getElem?_getD]⟩

/-- One more gate, reading wires that carry the functions listed in `l`. -/
theorem CAvail.gate (h : CAvail B n s S) (op : GateOp) (hop : op ∈ B) (l : List (BFn n)) (hl : l.length ≤ 2)
    (hlS : ∀ f ∈ l, f ∈ S) : CAvail B n (s + 1) (insert (fun x => op.eval (l.map fun f => f x)) S) := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  choose! wire w1 w2 using h4
  let g : Gate := ⟨op, l.map wire⟩
  have old (i : ℕ) (hi : i < n + gs.length) (x : Fin n → Bool) :
      (crun (gs ++ [g]) (List.ofFn x)).getD i false = (crun gs (List.ofFn x)).getD i false := by
    rw [crun_snoc, List.getD_append _ _ _ _ (by rw [crun_length]; simpa using hi)]
  refine ⟨gs ++ [g], by simp; omega, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h | h
    · exact h2 g' h
    · rw [List.mem_singleton.mp h]
      exact ⟨hop, by simpa [g] using hl⟩
  · intro j hj i hi
    rcases Nat.lt_or_ge j gs.length with hjl | hjl
    · rw [List.getElem_append_left hjl] at hi
      exact h3 j hjl i hi
    · have e : j = gs.length := by simp at hj; omega
      subst e
      simp only [List.getElem_concat_length, g, List.mem_map] at hi
      obtain ⟨f, hf, rfl⟩ := hi
      exact w1 f (hlS f hf)
  · rintro f (rfl | hf)
    · refine ⟨n + gs.length, by simp, fun x => ?_⟩
      rw [crun_snoc, List.getD_append_right _ _ _ _ (by rw [crun_length]; simp)]
      simp only [crun_length, List.length_ofFn, Nat.sub_self, List.getD_cons_zero, g, List.map_map]
      congr 1
      exact List.map_congr_left fun f hf => w2 f (hlS f hf) x
    · exact ⟨wire f, by have := w1 f hf; simp; omega, fun x => by rw [old _ (w1 f hf), w2 f hf]⟩

theorem CAvail.and (h : CAvail B n s S) (hB : GateOp.and ∈ B) {f g : BFn n} (hf : f ∈ S) (hg : g ∈ S) :
    CAvail B n (s + 1) (insert (fun x => f x && g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [f, g] (by simp) (by simp [hf, hg])

theorem CAvail.or (h : CAvail B n s S) (hB : GateOp.or ∈ B) {f g : BFn n} (hf : f ∈ S) (hg : g ∈ S) :
    CAvail B n (s + 1) (insert (fun x => f x || g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [f, g] (by simp) (by simp [hf, hg])

theorem CAvail.not (h : CAvail B n s S) (hB : GateOp.not ∈ B) {f : BFn n} (hf : f ∈ S) :
    CAvail B n (s + 1) (insert (fun x => !f x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.not hB [f] (by simp) (by simp [hf])

theorem CAvail.true (h : CAvail B n s S) (hB : GateOp.and ∈ B) : CAvail B n (s + 1) (insert (fun _ => Bool.true) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [] (by simp) (by simp)

theorem CAvail.false (h : CAvail B n s S) (hB : GateOp.or ∈ B) : CAvail B n (s + 1) (insert (fun _ => Bool.false) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [] (by simp) (by simp)

/-- AND of f and a list: one gate per list entry. -/
theorem CAvail.andList (h : CAvail B n s S) (hB : GateOp.and ∈ B) (l : List (BFn n)) (f : BFn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : CAvail B n (s + l.length) (insert (fun x => f x && l.all fun g => g x) S) := by
  induction l generalizing f s S with
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    have h1 := h.and hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.and_assoc]

/-- OR of f and a list: one gate per list entry. -/
theorem CAvail.orList (h : CAvail B n s S) (hB : GateOp.or ∈ B) (l : List (BFn n)) (f : BFn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : CAvail B n (s + l.length) (insert (fun x => f x || l.any fun g => g x) S) := by
  induction l generalizing f s S with
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_17
    have h1 := h.or hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.or_assoc]


private theorem wm__gh_jkivilin_03198308_17 : True := trivial

theorem CAvail.circuit (h : CAvail B n s S) {f : BFn n} (hf : f ∈ S) :
    ∃ C : Circuit, C.size ≤ s ∧ (∀ g ∈ C.gates, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧ C.output < n + C.size ∧
      (∀ (j : ℕ) (h : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < n + j) ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  obtain ⟨i, hi, hx⟩ := h4 f hf
  exact ⟨⟨gs, i⟩, h1, h2, hi, h3, hx⟩

theorem CAvail.hasCircuitSize (h : CAvail {GateOp.and, GateOp.or, GateOp.not} n s S) {f : BFn n} (hf : f ∈ S) :
    PEqualNP.MetaComplexity.HasCircuitSize n f s := by
  obtain ⟨C, h1, h2, _, _, h5⟩ := h.circuit hf
  exact ⟨C, h2, h1, h5⟩


end kit


/-!
# Numbers in bits modulo `2 ^ b - 1`: addition with end-around carry, multiplication by rotations
-/



open Finset
open PEqualNP.CircuitLowerBounds

section bits

/-- The number with the given bits, low bit first. -/
def cval (b : ℕ) (u : ℕ → Bool) : ℕ := ∑ i ∈ range b, if u i = true then 2 ^ i else 0

theorem cval_succ (b : ℕ) (u : ℕ → Bool) : cval (b + 1) u = cval b u + if u b = true then 2 ^ b else 0 := by
  unfold cval
  rw [Finset.sum_range_succ]

theorem cval_lt (b : ℕ) (u : ℕ → Bool) : cval b u < 2 ^ b := by
  induction b with
  | zero => simp [cval]
  | succ b ih =>
    rw [cval_succ, pow_succ]
    split_ifs <;> omega

theorem cval_false (b : ℕ) : cval b (fun _ => false) = 0 := by
  simp [cval]

def carryB (u w : ℕ → Bool) (c0 : Bool) : ℕ → Bool
  | 0 => c0
  | i + 1 => (u i && w i) || (carryB u w c0 i && (u i || w i))

def sumB (u w : ℕ → Bool) (c0 : Bool) (i : ℕ) : Bool := xor (xor (u i) (w i)) (carryB u w c0 i)

theorem ripple_val (u w : ℕ → Bool) (c0 : Bool) : ∀ j : ℕ,
    cval j (sumB u w c0) + 2 ^ j * (carryB u w c0 j).toNat = cval j u + cval j w + c0.toNat := by
  intro j
  induction j with
  | zero => simp [cval, carryB]
  | succ j ih =>
    rw [cval_succ, cval_succ, cval_succ, pow_succ]
    simp only [sumB, carryB]
    generalize cval j (sumB u w c0) = A at ih ⊢
    generalize cval j u = U at ih ⊢
    generalize cval j w = W at ih ⊢
    generalize 2 ^ j = P at ih ⊢
    rcases Bool.eq_false_or_eq_true (carryB u w c0 j) with hc | hc <;>
      rcases Bool.eq_false_or_eq_true (u j) with hu | hu <;>
      rcases Bool.eq_false_or_eq_true (w j) with hw | hw <;>
      simp [hc, hu, hw] at ih ⊢ <;> omega

/-- Addition modulo `2 ^ b - 1`: add, then add the carry. -/
def addB (b : ℕ) (u w : ℕ → Bool) : ℕ → Bool :=
  sumB (sumB u w false) (fun _ => false) (carryB u w false b)

theorem addB_val (b : ℕ) (u w : ℕ → Bool) :
    ∃ t : ℕ, cval b u + cval b w = cval b (addB b u w) + (2 ^ b - 1) * t := by
  have r1 := ripple_val u w false b
  have r2 := ripple_val (sumB u w false) (fun _ => false) (carryB u w false b) b
  rw [cval_false] at r2
  have l1 := cval_lt b u
  have l2 := cval_lt b w
  have l3 := cval_lt b (sumB u w false)
  have l4 := cval_lt b (addB b u w)
  have hp : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  unfold addB at l4 ⊢
  revert r1 r2
  generalize carryB (sumB u w false) (fun _ => false) (carryB u w false b) b = c'
  generalize carryB u w false b = c
  generalize cval b (sumB (sumB u w false) (fun _ => false) c) = R at l4 ⊢
  generalize cval b (sumB u w false) = A at l3
  generalize cval b u = U at l1
  generalize cval b w = W at l2
  generalize 2 ^ b = P at *
  intro r1 r2
  refine ⟨c.toNat, ?_⟩
  cases c <;> cases c' <;> simp at r1 r2 ⊢ <;> omega

/-- Rotation by one place: doubling modulo `2 ^ b - 1`. -/
def rotB (b : ℕ) (u : ℕ → Bool) : ℕ → Bool := fun i => if i = 0 then u (b - 1) else u (i - 1)

theorem rot_val (b : ℕ) (u : ℕ → Bool) :
    cval (b + 1) (rotB (b + 1) u) + (2 ^ (b + 1) - 1) * (u b).toNat = 2 * cval (b + 1) u := by
  have ha : (∑ i ∈ range b, if rotB (b + 1) u (i + 1) = true then 2 ^ (i + 1) else 0) = 2 * cval b u := by
    unfold cval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : rotB (b + 1) u (i + 1) = u i := by simp [rotB]
    rw [this, pow_succ]
    split_ifs <;> omega
  have hb0 : rotB (b + 1) u 0 = u b := by simp [rotB]
  have h1 : cval (b + 1) (rotB (b + 1) u) = (if u b = true then 1 else 0) + 2 * cval b u := by
    show (∑ i ∈ range (b + 1), if rotB (b + 1) u i = true then 2 ^ i else 0) = _
    rw [Finset.sum_range_succ', ha, hb0, pow_zero, add_comm]
  rw [h1, cval_succ, pow_succ]
  have hp : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  generalize cval b u = U
  generalize 2 ^ b = P at hp ⊢
  cases u b <;> simp <;> omega

def maskB (u : ℕ → Bool) (c : Bool) : ℕ → Bool := fun i => u i && c

theorem mask_val (b : ℕ) (u : ℕ → Bool) (c : Bool) : cval b (maskB u c) = c.toNat * cval b u := by
  cases c <;> simp [maskB, cval]

def rotIter (b : ℕ) (u : ℕ → Bool) : ℕ → (ℕ → Bool)
  | 0 => u
  | t + 1 => rotB b (rotIter b u t)

/-- Multiplication modulo `2 ^ b - 1`, one bit of the second factor at a time. -/
def mulAcc (b : ℕ) (u w : ℕ → Bool) : ℕ → (ℕ → Bool)
  | 0 => fun _ => false
  | t + 1 => addB b (mulAcc b u w t) (maskB (rotIter b u t) (w t))

theorem add_mod (b : ℕ) (u w : ℕ → Bool) :
    ((cval b (addB b u w) : ℕ) : ZMod (2 ^ b - 1)) = (cval b u : ZMod (2 ^ b - 1)) + cval b w := by
  obtain ⟨t, ht⟩ := addB_val b u w
  have := congrArg (Nat.cast : ℕ → ZMod (2 ^ b - 1)) ht
  push_cast at this
  rw [ZMod.natCast_self] at this
  simp at this
  exact this.symm

theorem rot_mod (b : ℕ) (u : ℕ → Bool) :
    ((cval (b + 1) (rotB (b + 1) u) : ℕ) : ZMod (2 ^ (b + 1) - 1)) = 2 * (cval (b + 1) u : ZMod (2 ^ (b + 1) - 1)) := by
  have := congrArg (Nat.cast : ℕ → ZMod (2 ^ (b + 1) - 1)) (rot_val b u)
  push_cast at this
  rw [ZMod.natCast_self] at this
  simpa using this

theorem rotIter_mod (b : ℕ) (u : ℕ → Bool) (t : ℕ) :
    ((cval (b + 1) (rotIter (b + 1) u t) : ℕ) : ZMod (2 ^ (b + 1) - 1)) =
      2 ^ t * (cval (b + 1) u : ZMod (2 ^ (b + 1) - 1)) := by
  induction t with
  | zero => simp [rotIter]
  | succ t ih =>
    show ((cval (b + 1) (rotB (b + 1) (rotIter (b + 1) u t)) : ℕ) : ZMod (2 ^ (b + 1) - 1)) = _
    rw [rot_mod, ih, pow_succ]
    ring

theorem mul_mod (b : ℕ) (u w : ℕ → Bool) (t : ℕ) :
    ((cval (b + 1) (mulAcc (b + 1) u w t) : ℕ) : ZMod (2 ^ (b + 1) - 1)) =
      (cval (b + 1) u : ZMod (2 ^ (b + 1) - 1)) * (cval t w : ZMod (2 ^ (b + 1) - 1)) := by
  induction t with
  | zero => simp [mulAcc, cval]
  | succ t ih =>
    show ((cval (b + 1) (addB (b + 1) (mulAcc (b + 1) u w t) (maskB (rotIter (b + 1) u t) (w t))) : ℕ) :
      ZMod (2 ^ (b + 1) - 1)) = _
    rw [add_mod, ih, mask_val, cval_succ t w]
    push_cast
    rw [rotIter_mod]
    cases w t <;> simp <;> ring

end bits


/-!
# The adders and the multiplier as gate lists
-/



open Finset
open PEqualNP.CircuitLowerBounds

section gates

/-- The basis: AND, OR, NOT. -/
abbrev Bs : Set GateOp := {GateOp.and, GateOp.or, GateOp.not}

variable {n s : ℕ} {S : Set (BFn n)}

theorem CAvail.xor (h : CAvail Bs n s S) {f g : BFn n} (hf : f ∈ S) (hg : g ∈ S) :
    CAvail Bs n (s + 4) (insert (fun x => Bool.xor (f x) (g x)) S) := by
  have h1 := h.or (by simp) hf hg
  have h2 := h1.and (by simp) (Set.mem_insert_of_mem _ hf) (Set.mem_insert_of_mem _ hg)
  have h3 := h2.not (by simp) (Set.mem_insert _ _)
  have h4 := h3.and (by simp) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert _ _)
  refine h4.weaken (by omega) ?_
  refine Set.insert_subset_iff.2 ⟨?_, fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)))⟩
  have e : (fun x => Bool.xor (f x) (g x)) = (fun x => (f x || g x) && !(f x && g x)) := by
    funext x
    cases f x <;> cases g x <;> rfl
  rw [e]
  exact Set.mem_insert _ _

theorem CAvail.maj (h : CAvail Bs n s S) {f g c : BFn n} (hf : f ∈ S) (hg : g ∈ S) (hc : c ∈ S) :
    CAvail Bs n (s + 4) (insert (fun x => (f x && g x) || (c x && (f x || g x))) S) := by
  have h1 := h.and (by simp) hf hg
  have h2 := h1.or (by simp) (Set.mem_insert_of_mem _ hf) (Set.mem_insert_of_mem _ hg)
  have h3 := h2.and (by simp) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)) (Set.mem_insert _ _)
  have h4 := h3.or (by simp) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert _ _)
  refine h4.weaken (by omega) ?_
  exact Set.insert_subset_iff.2 ⟨Set.mem_insert _ _, fun y hy => Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)))⟩

/-- A ripple adder: twelve gates for every bit. -/
theorem av_ripple (h : CAvail Bs n s S) (U W : ℕ → BFn n) (c0 : BFn n) (b : ℕ) (hU : ∀ i < b, U i ∈ S)
    (hW : ∀ i < b, W i ∈ S) (hc : c0 ∈ S) : ∀ j ≤ b, ∃ S' : Set (BFn n), S ⊆ S' ∧
      CAvail Bs n (s + j * 12) S' ∧
      (∀ i < j, (fun x => sumB (fun i => U i x) (fun i => W i x) (c0 x) i) ∈ S') ∧
      (fun x => carryB (fun i => U i x) (fun i => W i x) (c0 x) j) ∈ S' := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨S, subset_rfl, by simpa using h, fun i hi => absurd hi (Nat.not_lt_zero i), hc⟩
  | succ j ih =>
    intro hj
    obtain ⟨S1, hS1, h1, hs1, hc1⟩ := ih (by omega)
    have hUj : U j ∈ S1 := hS1 (hU j (by omega))
    have hWj : W j ∈ S1 := hS1 (hW j (by omega))
    have h2 := h1.xor hUj hWj
    have h3 := h2.xor (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hc1)
    have h4 := h3.maj (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hUj))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hWj))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc1))
    refine ⟨_, ?_, h4.weaken (by omega) subset_rfl, ?_, Set.mem_insert _ _⟩
    · intro y hy
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hS1 hy)))
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_18
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hs1 i h')))
      · subst h'
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- Addition modulo `2 ^ b - 1`: two ripple adders. -/
theorem av_add (h : CAvail Bs n s S) (U W : ℕ → BFn n) (b : ℕ) (hU : ∀ i < b, U i ∈ S)
    (hW : ∀ i < b, W i ∈ S) (hF : (fun _ => false) ∈ S) : ∃ S' : Set (BFn n), S ⊆ S' ∧
      CAvail Bs n (s + b * 24) S' ∧
      ∀ i < b, (fun x => addB b (fun i => U i x) (fun i => W i x) i) ∈ S' := by
  obtain ⟨S1, hS1, h1, hs1, hc1⟩ := av_ripple h U W (fun _ => false) b hU hW hF b le_rfl
  obtain ⟨S2, hS2, h2, hs2, -⟩ := av_ripple h1
    (fun i x => sumB (fun i => U i x) (fun i => W i x) false i) (fun _ _ => false)
    (fun x => carryB (fun i => U i x) (fun i => W i x) false b) b hs1 (fun _ _ => hS1 hF) hc1 b le_rfl
  exact ⟨S2, fun y hy => hS2 (hS1 hy), h2.weaken (by omega) subset_rfl, hs2⟩

/-- AND of every bit with one function: one gate for every bit. -/
theorem av_mask (h : CAvail Bs n s S) (V : ℕ → BFn n) (c : BFn n) (b : ℕ) (hV : ∀ i < b, V i ∈ S)
    (hc : c ∈ S) : ∀ j ≤ b, ∃ S' : Set (BFn n), S ⊆ S' ∧ CAvail Bs n (s + j) S' ∧
      ∀ i < j, (fun x => maskB (fun i => V i x) (c x) i) ∈ S' := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨S, subset_rfl, by simpa using h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    intro hj
    obtain ⟨S1, hS1, h1, hs1⟩ := ih (by omega)
    have h2 := h1.and (by simp) (hS1 (hV j (by omega))) (hS1 hc)
    refine ⟨_, fun y hy => Set.mem_insert_of_mem _ (hS1 hy), h2, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
    · exact Set.mem_insert_of_mem _ (hs1 i h')
    · subst h'
      exact Set.mem_insert _ _

private theorem wm__gh_jkivilin_03198308_18 : True := trivial

theorem rotIter_idx (b : ℕ) : ∀ (t i : ℕ), i < b + 1 →
    ∃ k, k < b + 1 ∧ ∀ u : ℕ → Bool, rotIter (b + 1) u t i = u k := by
  intro t
  induction t with
  | zero => intro i hi; exact ⟨i, hi, fun u => rfl⟩
  | succ t ih =>
    intro i hi
    by_cases h0 : i = 0
    · obtain ⟨k, hk, hu⟩ := ih b (by omega)
      refine ⟨k, hk, fun u => ?_⟩
      show rotB (b + 1) (rotIter (b + 1) u t) i = u k
      simp [rotB, h0, hu]
    · obtain ⟨k, hk, hu⟩ := ih (i - 1) (by omega)
      refine ⟨k, hk, fun u => ?_⟩
      show rotB (b + 1) (rotIter (b + 1) u t) i = u k
      simp [rotB, h0, hu]

/-- The multiplier: for every bit of the second factor a mask and an addition. -/
theorem av_mul (h : CAvail Bs n s S) (U W : ℕ → BFn n) (b : ℕ) (hU : ∀ i < b + 1, U i ∈ S)
    (hW : ∀ i < b + 1, W i ∈ S) (hF : (fun _ => false) ∈ S) : ∀ t ≤ b + 1, ∃ S' : Set (BFn n), S ⊆ S' ∧
      CAvail Bs n (s + t * ((b + 1) + (b + 1) * 24)) S' ∧
      ∀ i < b + 1, (fun x => mulAcc (b + 1) (fun i => U i x) (fun i => W i x) t i) ∈ S' := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨S, subset_rfl, by simpa using h, fun i _ => hF⟩
  | succ t ih =>
    intro ht
    obtain ⟨S1, hS1, h1, hs1⟩ := ih (by omega)
    have hV : ∀ i < b + 1, (fun x => rotIter (b + 1) (fun i => U i x) t i) ∈ S1 := by
      intro i hi
      obtain ⟨k, hk, hu⟩ := rotIter_idx b t i hi
      have e : (fun x => rotIter (b + 1) (fun i => U i x) t i) = U k := by
        funext x
        exact hu _
      rw [e]
      exact hS1 (hU k hk)
    obtain ⟨S2, hS2, h2, hs2⟩ := av_mask h1 (fun i x => rotIter (b + 1) (fun i => U i x) t i) (W t)
      (b + 1) hV (hS1 (hW t (by omega))) (b + 1) le_rfl
    obtain ⟨S3, hS3, h3, hs3⟩ := av_add h2
      (fun i x => mulAcc (b + 1) (fun i => U i x) (fun i => W i x) t i)
      (fun i x => maskB (fun i => rotIter (b + 1) (fun i => U i x) t i) (W t x) i) (b + 1)
      (fun i hi => hS2 (hs1 i hi)) hs2 (hS2 (hS1 hF))
    refine ⟨S3, fun y hy => hS3 (hS2 (hS1 hy)), h3.weaken (by ring_nf; omega) subset_rfl, hs3⟩

end gates


/-!
# From a formula to a circuit: evaluation modulo `2 ^ (B + 1) - 1`
-/



open Finset
open PEqualNP.CircuitLowerBounds

section conv

theorem two_pow_cast (B : ℕ) : ((2 ^ (B + 1) : ℕ) : ZMod (2 ^ (B + 1) - 1)) = 1 := by
  have h1 : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
  have h2 : ((2 ^ (B + 1) : ℕ) : ZMod (2 ^ (B + 1) - 1)) =
      (((2 ^ (B + 1) - 1 : ℕ) + 1 : ℕ) : ZMod (2 ^ (B + 1) - 1)) := by
    congr 1
    omega
  rw [h2, Nat.cast_add, ZMod.natCast_self]
  simp

/-- 2 is invertible modulo `2 ^ (B + 1) - 1`. -/
def inv2 (B : ℕ) : Invertible (2 : ZMod (2 ^ (B + 1) - 1)) where
  invOf := 2 ^ B
  invOf_mul_self := by
    have := two_pow_cast B
    push_cast at this
    exact (pow_succ _ _).symm.trans this
  mul_invOf_self := by
    have := two_pow_cast B
    push_cast at this
    exact (pow_succ' _ _).symm.trans this

theorem bits_sum : ∀ (k a : ℕ), a < 2 ^ k → cval k (fun i => a.testBit i) = a := by
  intro k
  induction k with
  | zero =>
    intro a ha
    simp at ha
    simp [cval, ha]
  | succ k ih =>
    intro a ha
    unfold cval
    rw [Finset.sum_range_succ']
    have h1 : ∀ t, (if a.testBit (t + 1) = true then 2 ^ (t + 1) else 0) =
        2 * (if (a / 2).testBit t = true then 2 ^ t else 0) := by
      intro t
      rw [Nat.testBit_succ, pow_succ]
      split_ifs <;> omega
    simp_rw [h1]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have := ih (a / 2) (by omega)
    unfold cval at this
    rw [← Finset.mul_sum, this]
    have h0 : (if a.testBit 0 = true then 2 ^ 0 else 0) = a % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    rw [h0]
    omega

variable {n : ℕ}

/-- The inputs as ring elements. -/
def xL (B : ℕ) (L : Fin (n * 3) → Bool) : Fin n × Fin 3 → ZMod (2 ^ (B + 1) - 1) :=
  fun i => if L (finProdFinEquiv i) = true then 1 else 0

/-- The gates for one node of a formula. -/
def gcost (B : ℕ) : ℕ := (B + 1) * ((B + 1) + (B + 1) * 24)

/-- **A formula as a circuit.** The bits of a number that is congruent to the value of the formula. -/
theorem av_formula (B : ℕ) (p : Formula (Fin n × Fin 3)) : ∀ (s : ℕ) (S : Set (BFn (n * 3))),
    CAvail Bs (n * 3) s S → (∀ i, (fun L : Fin (n * 3) → Bool => L i) ∈ S) → (fun _ => false) ∈ S →
    (fun _ => true) ∈ S → ∃ (S' : Set (BFn (n * 3))) (U : ℕ → BFn (n * 3)), S ⊆ S' ∧
      CAvail Bs (n * 3) (s + p.size * gcost B) S' ∧ (∀ i < B + 1, U i ∈ S') ∧
      ∀ L, ((cval (B + 1) (fun i => U i L) : ℕ) : ZMod (2 ^ (B + 1) - 1)) =
        @Formula.eval _ _ _ (inv2 B) (xL B L) p := by
  letI := inv2 B
  have hG : (B + 1) * 24 ≤ gcost B := by
    unfold gcost
    exact Nat.mul_le_mul_left _ (by omega)
  induction p with
  | var i =>
    intro s S h hin hF hT
    refine ⟨S, fun j => if j = 0 then (fun L => L (finProdFinEquiv i)) else (fun _ => false), subset_rfl,
      h.weaken (Nat.le_add_right _ _) subset_rfl, ?_, ?_⟩
    · intro j _
      show (if j = 0 then (fun L : Fin (n * 3) → Bool => L (finProdFinEquiv i)) else (fun _ => false)) ∈ S
      by_cases hj : j = 0
      · rw [if_pos hj]; exact hin _
      · rw [if_neg hj]; exact hF
    · intro L
      have : cval (B + 1) (fun j => (if j = 0 then (fun L : Fin (n * 3) → Bool => L (finProdFinEquiv i))
          else (fun _ => false)) L) = if L (finProdFinEquiv i) = true then 1 else 0 := by
        unfold cval
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h0
          exact absurd (Finset.mem_range.2 (Nat.succ_pos B)) h0
      rw [this]
      show _ = xL B L i
      unfold xL
      split_ifs <;> simp
  | const m e =>
    intro s S h hin hF hT
    haveI : NeZero (2 ^ (B + 1) - 1) := ⟨by
      have : 2 ≤ 2 ^ (B + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩
    refine ⟨S, fun j => fun _ => (((m : ZMod (2 ^ (B + 1) - 1)) * ⅟2 ^ e).val).testBit j, subset_rfl,
      h.weaken (Nat.le_add_right _ _) subset_rfl, ?_, ?_⟩
    · intro j _
      show (fun _ : Fin (n * 3) → Bool => (((m : ZMod (2 ^ (B + 1) - 1)) * ⅟2 ^ e).val).testBit j) ∈ S
      rcases Bool.eq_false_or_eq_true ((((m : ZMod (2 ^ (B + 1) - 1)) * ⅟2 ^ e).val).testBit j) with h' | h' <;>
        rw [h'] <;> first | exact hF | exact hT
    · intro L
      have hlt : ((m : ZMod (2 ^ (B + 1) - 1)) * ⅟2 ^ e).val < 2 ^ (B + 1) := by
        have := ZMod.val_lt ((m : ZMod (2 ^ (B + 1) - 1)) * ⅟2 ^ e)
        omega
      rw [bits_sum _ _ hlt, ZMod.natCast_zmod_val]
      rfl
  | add p q ihp ihq =>
    intro s S h hin hF hT
    obtain ⟨S1, U1, hS1, h1, hU1, hv1⟩ := ihp s S h hin hF hT
    obtain ⟨S2, U2, hS2, h2, hU2, hv2⟩ := ihq _ S1 h1 (fun i => hS1 (hin i)) (hS1 hF) (hS1 hT)
    obtain ⟨S3, hS3, h3, hU3⟩ := av_add h2 U1 U2 (B + 1) (fun i hi => hS2 (hU1 i hi)) hU2 (hS2 (hS1 hF))
    refine ⟨S3, fun i L => addB (B + 1) (fun i => U1 i L) (fun i => U2 i L) i,
      fun y hy => hS3 (hS2 (hS1 hy)), h3.weaken ?_ subset_rfl, hU3, ?_⟩
    · show s + p.size * gcost B + q.size * gcost B + (B + 1) * 24 ≤ s + (p.size + q.size + 1) * gcost B
      nlinarith [hG]
    · intro L
      rw [add_mod, hv1, hv2]
      rfl
  | mul p q ihp ihq =>
    intro s S h hin hF hT
    obtain ⟨S1, U1, hS1, h1, hU1, hv1⟩ := ihp s S h hin hF hT
    obtain ⟨S2, U2, hS2, h2, hU2, hv2⟩ := ihq _ S1 h1 (fun i => hS1 (hin i)) (hS1 hF) (hS1 hT)
    obtain ⟨S3, hS3, h3, hU3⟩ := av_mul h2 U1 U2 B (fun i hi => hS2 (hU1 i hi)) hU2 (hS2 (hS1 hF))
      (B + 1) le_rfl
    refine ⟨S3, fun i L => mulAcc (B + 1) (fun i => U1 i L) (fun i => U2 i L) (B + 1) i,
      fun y hy => hS3 (hS2 (hS1 hy)), h3.weaken ?_ subset_rfl, hU3, ?_⟩
    · show s + p.size * gcost B + q.size * gcost B + (B + 1) * ((B + 1) + (B + 1) * 24) ≤
        s + (p.size + q.size + 1) * gcost B
      unfold gcost
      nlinarith
    · intro L
      rw [mul_mod, hv1, hv2]
      rfl

end conv


/-!
# T1: Boolean circuits for list colouring with three colours
-/



open Finset
open PEqualNP.CircuitLowerBounds

section t1

theorem cval_zero_iff (b : ℕ) (u : ℕ → Bool) : cval b u = 0 ↔ ∀ i < b, u i = false := by
  induction b with
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_19
  | zero => simp [cval]
  | succ b ih =>
    rw [cval_succ]
    constructor
    · intro h i hi
      have h1 : cval b u = 0 := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
      · exact ih.1 h1 i h'
      · subst h'
        by_contra hne
        rw [if_pos (by simpa using hne)] at h
        have : 0 < 2 ^ i := by positivity
        omega
    · intro h
      rw [ih.2 (fun i hi => h i (by omega)), h b (by omega)]
      simp

private theorem wm__gh_jkivilin_03198308_19 : True := trivial

theorem cval_full_iff (b : ℕ) (u : ℕ → Bool) : cval b u = 2 ^ b - 1 ↔ ∀ i < b, u i = true := by
  induction b with
  | zero => simp [cval]
  | succ b ih =>
    rw [cval_succ, pow_succ]
    have hlt := cval_lt b u
    have hp : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    constructor
    · intro h i hi
      by_cases hb : u b = true
      · rw [if_pos hb] at h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
        · exact ih.1 (by omega) i h'
        · subst h'; exact hb
      · rw [if_neg hb] at h
        omega
    · intro h
      rw [ih.2 (fun i hi => h i (by omega)), if_pos (h b (by omega))]
      omega

theorem sq_bound (n k : ℕ) (hk : 1 ≤ k) : (n + 1) ^ 2 ≤ 36 * k ^ 2 * 2 ^ (n / (3 * k)) := by
  have h3k : 0 < 3 * k := by omega
  have h6k : 0 < 6 * k := by omega
  have hn1 : n + 1 ≤ 6 * k * 2 ^ (n / (6 * k)) := by
    have h1 : n / (6 * k) + 1 ≤ 2 ^ (n / (6 * k)) := Nat.lt_two_pow_self
    have h2 : n < 6 * k * (n / (6 * k) + 1) := Nat.lt_mul_div_succ n h6k
    calc n + 1 ≤ 6 * k * (n / (6 * k) + 1) := h2
      _ ≤ 6 * k * 2 ^ (n / (6 * k)) := Nat.mul_le_mul_left _ h1
  have hj : 2 * (n / (6 * k)) ≤ n / (3 * k) := by
    rw [Nat.le_div_iff_mul_le h3k]
    calc 2 * (n / (6 * k)) * (3 * k) = (n / (6 * k)) * (6 * k) := by ring
      _ ≤ n := Nat.div_mul_le_self n (6 * k)
  calc (n + 1) ^ 2 ≤ (6 * k * 2 ^ (n / (6 * k))) ^ 2 := Nat.pow_le_pow_left hn1 2
    _ = 36 * k ^ 2 * 2 ^ (2 * (n / (6 * k))) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n / (6 * k)) 2]; norm_num
    _ ≤ 36 * k ^ 2 * 2 ^ (n / (3 * k)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)

variable {n : ℕ}

/-- Is there a proper colouring that takes every colour from the given lists? The lists are `3 n` bits. -/
def colFn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : BFn (n * 3) :=
  fun L => decide (∃ f : Fin n → Fin 3, (∀ u v, G.Adj u v → f u ≠ f v) ∧
    ∀ v, L (finProdFinEquiv (v, f v)) = true)

/-- The colouring sum on 0/1 inputs is the number of list colourings. -/
theorem col_count (B : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Fin (n * 3) → Bool) :
    (∑ f : Fin n → Fin 3, (if ∀ u v, G.Adj u v → f u ≠ f v then ∏ v, xL B L (v, f v) else 0)) =
      (((univ.filter (fun f : Fin n → Fin 3 => (∀ u v, G.Adj u v → f u ≠ f v) ∧
        ∀ v, L (finProdFinEquiv (v, f v)) = true)).card : ℕ) : ZMod (2 ^ (B + 1) - 1)) := by
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : ∏ v, xL B L (v, f v) = if ∀ v, L (finProdFinEquiv (v, f v)) = true then 1 else 0 := by
    unfold xL
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    simp
  rw [this]
  by_cases h1 : ∀ u v, G.Adj u v → f u ≠ f v
  · by_cases h2 : ∀ v, L (finProdFinEquiv (v, f v)) = true
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

theorem dvd_small {M r : ℕ} (hr : r < M + 1) : M ∣ r ↔ r = 0 ∨ r = M := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases Nat.eq_zero_or_pos c with h | h
    · left; rw [h]; simp
    · right
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp
      · have : c = 1 := by
          by_contra hc
          have h2 : 2 ≤ c := by omega
          have := Nat.mul_le_mul_left M h2
          omega
        rw [this]; simp
  · rintro (h | h)
    · rw [h]; exact dvd_zero _
    · rw [h]

/-- **T1.** For every degree bound `D` and every `k ≥ 1` there is a constant `C`: for every graph on `n`
vertices with all degrees at most `D`, the question whether the lists `L` (one bit for each vertex and
colour) admit a proper colouring has a circuit over AND, OR, NOT of fan-in two with at most
`C 2 ^ (n / k)` gates. -/
theorem T1 (D k : ℕ) (hk : 1 ≤ k) : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ D) → PEqualNP.MetaComplexity.HasCircuitSize (n * 3) (colFn G) (C * 2 ^ (n / k)) := by
  obtain ⟨C0, h0⟩ := T0a D (3 * k) (by omega)
  refine ⟨(8 + 100 * C0) * (36 * k ^ 2), fun n G _ hD => ?_⟩
  obtain ⟨p, hp, he⟩ := h0 n G hD
  -- the circuit
  have hin := CAvail.inputs Bs (n * 3)
  have hT := hin.true (by simp)
  have hF := hT.false (by simp)
  obtain ⟨S1, U, hS1, h1, hU, hv⟩ := av_formula (2 * n + 1) p _ _ hF
    (fun i => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hF1 : (fun _ => false) ∈ S1 := hS1 (Set.mem_insert _ _)
  have hT1 : (fun _ => true) ∈ S1 := hS1 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hl : ∀ g ∈ (List.range (2 * n + 1 + 1)).map U, g ∈ S1 := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact hU i (List.mem_range.1 hi)
  have h2 := CAvail.orList h1 (by simp) ((List.range (2 * n + 1 + 1)).map U) (fun _ => false) hF1 hl
  have h3 := h2.andList (by simp) ((List.range (2 * n + 1 + 1)).map U) (fun _ => true)
    (Set.mem_insert_of_mem _ hT1) (fun g hg => Set.mem_insert_of_mem _ (hl g hg))
  have h4 := h3.not (by simp) (Set.mem_insert _ _)
  have h5 := h4.and (by simp) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert _ _)
  -- its function
  have hfun : (fun x : Fin (n * 3) → Bool =>
      (false || ((List.range (2 * n + 1 + 1)).map U).any fun g => g x) &&
        !(true && ((List.range (2 * n + 1 + 1)).map U).all fun g => g x)) = colFn G := by
    funext L
    have hval := hv L
    rw [@he (ZMod (2 ^ (2 * n + 1 + 1) - 1)) _ (inv2 (2 * n + 1)) (xL (2 * n + 1) L), col_count] at hval
    have hr := cval_lt (2 * n + 1 + 1) (fun i => U i L)
    have hpow : 1 ≤ 2 ^ (2 * n + 1 + 1) := Nat.one_le_two_pow
    have hN : (univ.filter (fun f : Fin n → Fin 3 => (∀ u v, G.Adj u v → f u ≠ f v) ∧
        ∀ v, L (finProdFinEquiv (v, f v)) = true)).card < 2 ^ (2 * n + 1 + 1) - 1 := by
      have h1 : (univ.filter (fun f : Fin n → Fin 3 => (∀ u v, G.Adj u v → f u ≠ f v) ∧
          ∀ v, L (finProdFinEquiv (v, f v)) = true)).card ≤ 3 ^ n := by
        refine le_trans (Finset.card_le_univ _) (le_of_eq ?_)
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have h2 : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
      have h3 : 2 ^ (2 * n + 1 + 1) = 4 * 4 ^ n := by
        rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, pow_add, pow_mul]; norm_num; ring
      have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
      omega
    have key : (cval (2 * n + 1 + 1) (fun i => U i L) = 0 ∨
        cval (2 * n + 1 + 1) (fun i => U i L) = 2 ^ (2 * n + 1 + 1) - 1) ↔
        (univ.filter (fun f : Fin n → Fin 3 => (∀ u v, G.Adj u v → f u ≠ f v) ∧
          ∀ v, L (finProdFinEquiv (v, f v)) = true)).card = 0 := by
      rw [← dvd_small (by omega), ← ZMod.natCast_eq_zero_iff, hval, ZMod.natCast_eq_zero_iff]
      constructor
      · intro hd
        exact Nat.eq_zero_of_dvd_of_lt hd hN
      · intro h
        rw [h]; exact dvd_zero _
    rw [cval_zero_iff, cval_full_iff] at key
    rw [Bool.eq_iff_iff]
    unfold colFn
    rw [decide_eq_true_eq]
    simp only [Bool.false_or, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.all_eq_false, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨⟨g, ⟨i, hi, rfl⟩, hg⟩, ⟨g', ⟨i', hi', rfl⟩, hg'⟩⟩
      by_contra hno
      have hc : (univ.filter (fun f : Fin n → Fin 3 => (∀ u v, G.Adj u v → f u ≠ f v) ∧
          ∀ v, L (finProdFinEquiv (v, f v)) = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ hf
        exact hno ⟨f, hf⟩
      rcases key.2 hc with h | h
      · have := h i hi
        rw [this] at hg
        exact absurd hg (by simp)
      · exact hg' (h i' hi')
    · rintro ⟨f, hf⟩
      have hc : ¬ (univ.filter (fun f : Fin n → Fin 3 => (∀ u v, G.Adj u v → f u ≠ f v) ∧
          ∀ v, L (finProdFinEquiv (v, f v)) = true)).card = 0 := by
        rw [Finset.card_eq_zero]
        intro h
        have : f ∈ (univ.filter (fun f : Fin n → Fin 3 => (∀ u v, G.Adj u v → f u ≠ f v) ∧
          ∀ v, L (finProdFinEquiv (v, f v)) = true)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩
        rw [h] at this
        exact absurd this (Finset.notMem_empty _)
      have hk' : ¬ ((∀ i < 2 * n + 1 + 1, U i L = false) ∨ (∀ i < 2 * n + 1 + 1, U i L = true)) :=
        fun h => hc (key.1 h)
      rw [not_or] at hk'
      obtain ⟨ha, hb⟩ := hk'
      rw [not_forall] at ha hb
      obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      rw [Classical.not_imp] at hi hj
      refine ⟨⟨U i, ⟨i, hi.1, rfl⟩, by simpa using hi.2⟩, ⟨U j, ⟨j, hj.1, rfl⟩, by simpa using hj.2⟩⟩
  refine CAvail.hasCircuitSize (h5.weaken ?_ subset_rfl) (by rw [← hfun]; exact Set.mem_insert _ _)
  -- the size
  have hsq := sq_bound n k hk
  have h2a : n / (3 * k) + n / (3 * k) ≤ n / k := by
    have : n / (3 * k) = n / k / 3 := by rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [this]
    have h3 := Nat.div_mul_le_self (n / k) 3
    generalize n / k / 3 = f at h3 ⊢
    generalize n / k = g at h3 ⊢
    omega
  have hp2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2a
  rw [pow_add] at hp2
  have hg : gcost (2 * n + 1) = 100 * (n + 1) ^ 2 := by
    unfold gcost; ring
  simp only [List.length_map, List.length_range]
  rw [hg]
  have hW : 1 ≤ 2 ^ (n / (3 * k)) := Nat.one_le_two_pow
  generalize 2 ^ (n / (3 * k)) = W at hp hsq hp2 hW
  generalize 2 ^ (n / k) = V at hp2 ⊢
  have hn1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hlin : 0 + 1 + 1 + (2 * n + 1 + 1) + (2 * n + 1 + 1) + 1 + 1 ≤ 8 * (n + 1) ^ 2 := by nlinarith
  calc 0 + 1 + 1 + p.size * (100 * (n + 1) ^ 2) + (2 * n + 1 + 1) + (2 * n + 1 + 1) + 1 + 1
      ≤ 8 * (n + 1) ^ 2 + (C0 * W) * (100 * (n + 1) ^ 2) := by
        have := Nat.mul_le_mul_right (100 * (n + 1) ^ 2) hp
        omega
    _ = (8 + 100 * C0 * W) * (n + 1) ^ 2 := by ring
    _ ≤ ((8 + 100 * C0) * W) * (36 * k ^ 2 * W) := by
        refine Nat.mul_le_mul ?_ hsq
        nlinarith
    _ = (8 + 100 * C0) * (36 * k ^ 2) * (W * W) := by ring
    _ ≤ (8 + 100 * C0) * (36 * k ^ 2) * V := Nat.mul_le_mul_left _ hp2

end t1



/-!
# Formulas with values in a small field as De Morgan formulas (Spira's balancing)
-/



open PEqualNP.MetaComplexity

section leafsize

variable {N : ℕ}

theorem hls_mono {f : BFn N} {s s' : ℕ} (h : HasLeafSize N f s) (hs : s ≤ s') : HasLeafSize N f s' := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨φ, le_trans h1 hs, h2⟩

theorem hls_and {f g : BFn N} {s t : ℕ} (hf : HasLeafSize N f s) (hg : HasLeafSize N g t) :
    HasLeafSize N (fun L => f L && g L) (s + t) := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨DMFormula.and φ ψ, Nat.add_le_add h1 h3, fun x => by simp [DMFormula.eval, h2, h4]⟩

-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_20
private theorem wm__gh_jkivilin_03198308_20 : True := trivial

theorem hls_or {f g : BFn N} {s t : ℕ} (hf : HasLeafSize N f s) (hg : HasLeafSize N g t) :
    HasLeafSize N (fun L => f L || g L) (s + t) := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  exact ⟨DMFormula.or φ ψ, Nat.add_le_add h1 h3, fun x => by simp [DMFormula.eval, h2, h4]⟩

theorem hls_const (i0 : Fin N) (b : Bool) : HasLeafSize N (fun _ => b) 2 := by
  cases b
  · exact ⟨DMFormula.and (DMFormula.lit i0 true) (DMFormula.lit i0 false), le_rfl, fun x => by
      simp [DMFormula.eval]⟩
  · exact ⟨DMFormula.or (DMFormula.lit i0 true) (DMFormula.lit i0 false), le_rfl, fun x => by
      simp [DMFormula.eval]⟩

theorem hls_lit (i : Fin N) (b : Bool) : HasLeafSize N (fun L => if b then L i else !L i) 1 :=
  ⟨DMFormula.lit i b, le_rfl, fun x => rfl⟩

/-- The OR over a list of functions. -/
theorem hls_any {β : Type} (i0 : Fin N) (l : List β) (f : β → BFn N) (s : ℕ) (hs : 2 ≤ s)
    (h : ∀ b ∈ l, HasLeafSize N (f b) s) :
    HasLeafSize N (fun L => l.any fun b => f b L) ((l.length + 1) * s) := by
  induction l with
  | nil => exact hls_mono (hls_const i0 false) (by simpa using hs)
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    refine hls_mono (hls_or h1 h2) ?_
    simp only [List.length_cons]
    nlinarith

end leafsize

section spira

variable {σ : Type}

/-- The number of leaves. -/
def Formula.lv : Formula σ → ℕ
  | .var _ => 1
  | .const _ _ => 1
  | .add a b => a.lv + b.lv
  | .mul a b => a.lv + b.lv

theorem Formula.lv_pos (p : Formula σ) : 1 ≤ p.lv := by
  induction p with
  | var i => exact le_rfl
  | const m e => exact le_rfl
  | add a b iha ihb => show 1 ≤ a.lv + b.lv; omega
  | mul a b iha ihb => show 1 ≤ a.lv + b.lv; omega

theorem Formula.lv_le_size (p : Formula σ) : p.lv ≤ p.size := by
  induction p with
  | var i => exact le_rfl
  | const m e => exact le_rfl
  | add a b iha ihb => show a.lv + b.lv ≤ a.size + b.size + 1; omega
  | mul a b iha ihb => show a.lv + b.lv ≤ a.size + b.size + 1; omega

/-- The same formula with one more variable, the hole. -/
def Formula.lift : Formula σ → Formula (Option σ)
  | .var i => .var (some i)
  | .const m e => .const m e
  | .add a b => .add a.lift b.lift
  | .mul a b => .mul a.lift b.lift

theorem Formula.lift_lv (p : Formula σ) : p.lift.lv = p.lv := by
  induction p with
  | var i => rfl
  | const m e => rfl
  | add a b iha ihb => show a.lift.lv + b.lift.lv = a.lv + b.lv; rw [iha, ihb]
  | mul a b iha ihb => show a.lift.lv + b.lift.lv = a.lv + b.lv; rw [iha, ihb]

theorem Formula.lift_eval {R : Type} [CommRing R] [Invertible (2 : R)] (p : Formula σ) (y : Option σ → R) :
    p.lift.eval y = p.eval (fun i => y (some i)) := by
  induction p with
  | var i => rfl
  | const m e => rfl
  | add a b iha ihb => show a.lift.eval y + b.lift.eval y = _; rw [iha, ihb]; rfl
  | mul a b iha ihb => show a.lift.eval y * b.lift.eval y = _; rw [iha, ihb]; rfl

/-- The hole filled with a constant. -/
def Formula.plug (b : ℤ) : Formula (Option σ) → Formula σ
  | .var none => .const b 0
  | .var (some i) => .var i
  | .const m e => .const m e
  | .add a c => .add (a.plug b) (c.plug b)
  | .mul a c => .mul (a.plug b) (c.plug b)

theorem Formula.plug_lv (b : ℤ) (p : Formula (Option σ)) : (p.plug b).lv = p.lv := by
  induction p with
  | var i => cases i <;> rfl
  | const m e => rfl
  | add a c iha ihc => show (a.plug b).lv + (c.plug b).lv = a.lv + c.lv; rw [iha, ihc]
  | mul a c iha ihc => show (a.plug b).lv + (c.plug b).lv = a.lv + c.lv; rw [iha, ihc]

theorem Formula.plug_eval {R : Type} [CommRing R] [Invertible (2 : R)] (b : ℤ) (p : Formula (Option σ))
    (x : σ → R) : (p.plug b).eval x = p.eval (fun o => o.elim (b : R) x) := by
  induction p with
  | var i =>
    cases i
    · show (b : R) * ⅟2 ^ 0 = (b : R)
      simp
    · rfl
  | const m e => rfl
  | add a c iha ihc => show (a.plug b).eval x + (c.plug b).eval x = _; rw [iha, ihc]; rfl
  | mul a c iha ihc => show (a.plug b).eval x * (c.plug b).eval x = _; rw [iha, ihc]; rfl

/-- A subformula with more than `t / 2` and at most `t` leaves, and the rest with a hole in its place. -/
theorem Formula.split (p : Formula σ) (t : ℕ) (ht : 1 ≤ t) (h : t < p.lv) :
    ∃ (c : Formula (Option σ)) (g : Formula σ), g.lv ≤ t ∧ t < 2 * g.lv ∧ c.lv + g.lv = p.lv + 1 ∧
      ∀ (R : Type) [CommRing R] [Invertible (2 : R)] (x : σ → R),
        p.eval x = c.eval (fun o => o.elim (g.eval x) x) := by
  induction p with
  | var i => exact absurd h (by show ¬ t < 1; omega)
  | const m e => exact absurd h (by show ¬ t < 1; omega)
  | add a b iha ihb =>
    have hlv : (Formula.add a b).lv = a.lv + b.lv := rfl
    rw [hlv] at h ⊢
    by_cases hab : b.lv ≤ a.lv
    · by_cases hat : a.lv ≤ t
      · refine ⟨.add (.var none) b.lift, a, hat, by omega, ?_, fun R _ _ x => ?_⟩
        · show 1 + b.lift.lv + a.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x + b.eval x = a.eval x + b.lift.eval _
          rw [Formula.lift_eval]; rfl
      · obtain ⟨c, g, h1, h2, h3, h4⟩ := iha (by omega)
        refine ⟨.add c b.lift, g, h1, h2, ?_, fun R _ _ x => ?_⟩
        · show c.lv + b.lift.lv + g.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x + b.eval x = c.eval _ + b.lift.eval _
          rw [Formula.lift_eval, h4 R x]; rfl
    · by_cases hbt : b.lv ≤ t
      · refine ⟨.add a.lift (.var none), b, hbt, by omega, ?_, fun R _ _ x => ?_⟩
        · show a.lift.lv + 1 + b.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x + b.eval x = a.lift.eval _ + b.eval x
          rw [Formula.lift_eval]; rfl
      · obtain ⟨c, g, h1, h2, h3, h4⟩ := ihb (by omega)
        refine ⟨.add a.lift c, g, h1, h2, ?_, fun R _ _ x => ?_⟩
        · show a.lift.lv + c.lv + g.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x + b.eval x = a.lift.eval _ + c.eval _
          rw [Formula.lift_eval, h4 R x]; rfl
  | mul a b iha ihb =>
    have hlv : (Formula.mul a b).lv = a.lv + b.lv := rfl
    rw [hlv] at h ⊢
    by_cases hab : b.lv ≤ a.lv
    · by_cases hat : a.lv ≤ t
      · refine ⟨.mul (.var none) b.lift, a, hat, by omega, ?_, fun R _ _ x => ?_⟩
        · show 1 + b.lift.lv + a.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x * b.eval x = a.eval x * b.lift.eval _
          rw [Formula.lift_eval]; rfl
      · obtain ⟨c, g, h1, h2, h3, h4⟩ := iha (by omega)
        refine ⟨.mul c b.lift, g, h1, h2, ?_, fun R _ _ x => ?_⟩
        · show c.lv + b.lift.lv + g.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x * b.eval x = c.eval _ * b.lift.eval _
          rw [Formula.lift_eval, h4 R x]; rfl
    · by_cases hbt : b.lv ≤ t
      · refine ⟨.mul a.lift (.var none), b, hbt, by omega, ?_, fun R _ _ x => ?_⟩
        · show a.lift.lv + 1 + b.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x * b.eval x = a.lift.eval _ * b.eval x
          rw [Formula.lift_eval]; rfl
      · obtain ⟨c, g, h1, h2, h3, h4⟩ := ihb (by omega)
        refine ⟨.mul a.lift c, g, h1, h2, ?_, fun R _ _ x => ?_⟩
        · show a.lift.lv + c.lv + g.lv = _; rw [Formula.lift_lv]; omega
        · show a.eval x * b.eval x = a.lift.eval _ * c.eval _
          rw [Formula.lift_eval, h4 R x]; rfl

end spira




open PEqualNP.MetaComplexity

section ind

variable {q : ℕ} [Fact q.Prime] [Invertible (2 : ZMod q)] {N : ℕ}

/-- Every indicator `F = a` has a De Morgan formula with at most `s` leaves. -/
def IndL (F : (Fin N → Bool) → ZMod q) (s : ℕ) : Prop :=
  ∀ a : ZMod q, HasLeafSize N (fun L => decide (F L = a)) s

omit [Invertible (2 : ZMod q)] in
theorem IndL.mono {F : (Fin N → Bool) → ZMod q} {s s' : ℕ} (h : IndL F s) (hs : s ≤ s') : IndL F s' :=
  fun a => hls_mono (h a) hs

omit [Invertible (2 : ZMod q)] in
theorem ind_const (i0 : Fin N) (c : ZMod q) : IndL (fun _ : Fin N → Bool => c) 2 :=
  fun a => hls_const i0 (decide (c = a))

omit [Invertible (2 : ZMod q)] in
theorem ind_addc (b : ZMod q) {G : (Fin N → Bool) → ZMod q} {s : ℕ} (h : IndL G s) :
    IndL (fun L => b + G L) s := by
  intro a
  have e : (fun L => decide (b + G L = a)) = fun L => decide (G L = a - b) := by
    funext L
    exact decide_eq_decide.2 eq_sub_iff_add_eq'.symm
  rw [e]
  exact h (a - b)

omit [Invertible (2 : ZMod q)] in
theorem ind_mulc (i0 : Fin N) (b : ZMod q) {G : (Fin N → Bool) → ZMod q} {s : ℕ} (h : IndL G s)
    (hs : 2 ≤ s) : IndL (fun L => b * G L) s := by
  intro a
  by_cases hb : b = 0
  · have e : (fun L => decide (b * G L = a)) = fun _ => decide ((0 : ZMod q) = a) := by
      funext L
      rw [hb, zero_mul]
    rw [e]
    exact hls_mono (hls_const i0 _) hs
  · have e : (fun L => decide (b * G L = a)) = fun L => decide (G L = b⁻¹ * a) := by
      funext L
      exact decide_eq_decide.2 (eq_inv_mul_iff_mul_eq₀ hb).symm
    rw [e]
    exact h _

omit [Invertible (2 : ZMod q)] in
/-- Spira's step: `F` is a function of `g` and of the input. -/
theorem ind_comb (i0 : Fin N) (g : (Fin N → Bool) → ZMod q) (Fb : ZMod q → (Fin N → Bool) → ZMod q)
    (F : (Fin N → Bool) → ZMod q) (hF : ∀ L, F L = Fb (g L) L) {s1 s2 : ℕ} (hg : IndL g s1)
    (hb : ∀ b, IndL (Fb b) s2) (hs : 2 ≤ s1 + s2) : IndL F ((q + 1) * (s1 + s2)) := by
  intro a
  have e : (fun L => decide (F L = a)) = fun L => (Finset.univ : Finset (ZMod q)).toList.any
      fun b => decide (g L = b) && decide (Fb b L = a) := by
    funext L
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    constructor
    · intro h
      exact ⟨g L, by simp, by simp [← hF, h]⟩
    · rintro ⟨b, -, hb'⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb'
      rw [hF, hb'.1]
      exact hb'.2
  rw [e]
  have hlen : (Finset.univ : Finset (ZMod q)).toList.length = q := by
    rw [Finset.length_toList, Finset.card_univ, ZMod.card]
  have := hls_any i0 (Finset.univ : Finset (ZMod q)).toList
    (fun b L => decide (g L = b) && decide (Fb b L = a)) (s1 + s2) hs
    (fun b _ => hls_and (hg b) (hb b a))
  rw [hlen] at this
  exact this

variable {σ : Type}

/-- Without balancing: at most `(2 (q + 1)) ^ leaves`. -/
theorem ind_direct (i0 : Fin N) (X : (Fin N → Bool) → σ → ZMod q) (hX : ∀ i, IndL (fun L => X L i) 2) :
    ∀ p : Formula σ, IndL (fun L => p.eval (X L)) ((2 * (q + 1)) ^ p.lv) := by
  have hK : 2 ≤ 2 * (q + 1) := by omega
  have hpow : ∀ j : ℕ, 1 ≤ j → 2 * (q + 1) ≤ (2 * (q + 1)) ^ j := fun j hj => by
    calc 2 * (q + 1) = (2 * (q + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (q + 1)) ^ j := Nat.pow_le_pow_right (by omega) hj
  have key : ∀ x y : ℕ, 2 * (q + 1) ≤ x → 2 * (q + 1) ≤ y → (q + 1) * (x + y) ≤ x * y := by
    intro x y hx hy
    nlinarith [Nat.mul_le_mul_left x hy, Nat.mul_le_mul_right y hx]
  intro p
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_21
  induction p with
  | var i => exact (hX i).mono (le_trans hK (hpow 1 le_rfl))
  | const m e => exact (ind_const i0 _).mono (le_trans hK (hpow 1 le_rfl))
  | add a b iha ihb =>
    have h := ind_comb i0 (fun L => a.eval (X L)) (fun c L => c + b.eval (X L))
      (fun L => (Formula.add a b).eval (X L)) (fun L => rfl) iha (fun c => ind_addc c ihb) (by
        have := hpow a.lv a.lv_pos; omega)
    refine h.mono ?_
    show _ ≤ (2 * (q + 1)) ^ (a.lv + b.lv)
    rw [pow_add]
    exact key _ _ (hpow _ a.lv_pos) (hpow _ b.lv_pos)
  | mul a b iha ihb =>
    have h := ind_comb i0 (fun L => a.eval (X L)) (fun c L => c * b.eval (X L))
      (fun L => (Formula.mul a b).eval (X L)) (fun L => rfl) iha
      (fun c => ind_mulc i0 c ihb (le_trans hK (hpow _ b.lv_pos))) (by
        have := hpow a.lv a.lv_pos; omega)
    refine h.mono ?_
    show _ ≤ (2 * (q + 1)) ^ (a.lv + b.lv)
    rw [pow_add]
    exact key _ _ (hpow _ a.lv_pos) (hpow _ b.lv_pos)

/-- The numbers of leaves that depth `d` of balancing can handle. -/
def Nd : ℕ → ℕ
  | 0 => 4
  | d + 1 => (3 * Nd d - 1) / 2

private theorem wm__gh_jkivilin_03198308_21 : True := trivial

theorem Nd_ge (d : ℕ) : 4 ≤ Nd d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => show 4 ≤ (3 * Nd d - 1) / 2; omega

theorem Nd_grow (d : ℕ) : 4 * 5 ^ d ≤ 4 ^ d * Nd d := by
  induction d with
  | zero => simp [Nd]
  | succ d ih =>
    have h4 := Nd_ge d
    have h2 : 5 * Nd d ≤ 4 * Nd (d + 1) := by
      show 5 * Nd d ≤ 4 * ((3 * Nd d - 1) / 2)
      omega
    calc 4 * 5 ^ (d + 1) = 5 * (4 * 5 ^ d) := by ring
      _ ≤ 5 * (4 ^ d * Nd d) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ d * (5 * Nd d) := by ring
      _ ≤ 4 ^ d * (4 * Nd (d + 1)) := Nat.mul_le_mul_left _ h2
      _ = 4 ^ (d + 1) * Nd (d + 1) := by ring

/-- **Balancing.** A formula with at most `Nd d` leaves: every indicator has at most
`(2 (q + 1)) ^ (4 + d)` leaves. -/
theorem spira (i0 : Fin N) (X : (Fin N → Bool) → σ → ZMod q) (hX : ∀ i, IndL (fun L => X L i) 2) :
    ∀ d : ℕ, ∀ p : Formula σ, p.lv ≤ Nd d → IndL (fun L => p.eval (X L)) ((2 * (q + 1)) ^ (4 + d)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    exact (ind_direct i0 X hX p).mono (Nat.pow_le_pow_right (by omega) hp)
  | succ d ih =>
    intro p hp
    by_cases hsmall : p.lv ≤ Nd d
    · exact (ih p hsmall).mono (Nat.pow_le_pow_right (by omega) (by omega))
    · have h4 := Nd_ge d
      obtain ⟨c, g, h1, h2, h3, h5⟩ := p.split (Nd d) (by omega) (by omega)
      have hc : c.lv ≤ Nd d := by
        have : p.lv ≤ (3 * Nd d - 1) / 2 := hp
        omega
      have hF : ∀ L, p.eval (X L) = (c.plug ((g.eval (X L)).val : ℤ)).eval (X L) := by
        intro L
        rw [Formula.plug_eval, h5 (ZMod q) (X L)]
        congr 1
        funext o
        cases o
        · show g.eval (X L) = (((g.eval (X L)).val : ℤ) : ZMod q)
          simp
        · rfl
      have h := ind_comb i0 (fun L => g.eval (X L)) (fun b L => (c.plug (b.val : ℤ)).eval (X L))
        (fun L => p.eval (X L)) hF (ih g h1)
        (fun b => ih _ (by rw [Formula.plug_lv]; exact hc)) (by
          have : 2 ≤ (2 * (q + 1)) ^ (4 + d) := by
            calc 2 ≤ 2 * (q + 1) := by omega
              _ = (2 * (q + 1)) ^ 1 := (pow_one _).symm
              _ ≤ (2 * (q + 1)) ^ (4 + d) := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
      refine h.mono (le_of_eq ?_)
      rw [show 4 + (d + 1) = (4 + d) + 1 by ring, pow_succ]
      ring

end ind


/-!
# A covering lemma: few points that are good for every element of a set
-/



open Finset

section cover

variable {Λ Ω : Type} [Fintype Ω] [DecidableEq Λ] [DecidableEq Ω] (good : Λ → Ω → Prop)
  [∀ a b, Decidable (good a b)]

/-- If every element has at least a `1 / r` part of the points good, some point is good for a `1 / r`
part of the elements. -/
theorem pick (r : ℕ) (A : Finset Λ) (hA : A.Nonempty) [Nonempty Ω]
    (h : ∀ a ∈ A, Fintype.card Ω ≤ r * (univ.filter (fun b => good a b)).card) :
    ∃ b : Ω, A.card ≤ r * (A.filter (fun a => good a b)).card := by
  by_contra hno
  push_neg at hno
  have h1 : ∑ b : Ω, (A.filter (fun a => good a b)).card = ∑ a ∈ A, (univ.filter (fun b => good a b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∑ b : Ω, r * (A.filter (fun a => good a b)).card < ∑ _b : Ω, A.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => hno b)
  have h3 : ∑ _a ∈ A, Fintype.card Ω ≤ ∑ a ∈ A, r * (univ.filter (fun b => good a b)).card :=
    Finset.sum_le_sum h
  rw [← Finset.mul_sum, h1, Finset.mul_sum] at h2
  rw [Finset.sum_const, smul_eq_mul] at h2 h3
  rw [Finset.card_univ] at h2
  have : A.card * Fintype.card Ω = Fintype.card Ω * A.card := Nat.mul_comm _ _
  omega

/-- After `i` points the elements not yet served are at most a `((r - 1) / r) ^ i` part. -/
theorem shrink (r : ℕ) (hr : 1 ≤ r) [Nonempty Ω] (A : Finset Λ)
    (h : ∀ a ∈ A, Fintype.card Ω ≤ r * (univ.filter (fun b => good a b)).card) :
    ∀ i : ℕ, ∃ W : Finset Ω, W.card ≤ i ∧
      r ^ i * (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).card ≤ (r - 1) ^ i * A.card := by
  intro i
  induction i with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    simp
  | succ i ih =>
    obtain ⟨W, hW, hle⟩ := ih
    by_cases hne : (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).Nonempty
    · obtain ⟨b, hb⟩ := pick good r _ hne (fun a ha => h a (Finset.mem_filter.1 ha).1)
      refine ⟨insert b W, le_trans (Finset.card_insert_le _ _) (by omega), ?_⟩
      have hsplit : A.filter (fun a => ∀ b' ∈ insert b W, ¬ good a b') =
          (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => ¬ good a b) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
        tauto
      have hcard : ((A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => good a b)).card +
          ((A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => ¬ good a b)).card =
          (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext a
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro a h1 h2
          exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      rw [hsplit]
      have h5 : r * ((A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => ¬ good a b)).card ≤
          (r - 1) * (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).card := by
        have e : r = (r - 1) + 1 := by omega
        generalize ((A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => ¬ good a b)).card = y at hcard ⊢
        generalize ((A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => good a b)).card = x at hcard hb
        generalize (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).card = z at hcard hb ⊢
        subst hcard
        nlinarith
      calc r ^ (i + 1) * ((A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => ¬ good a b)).card
          = r ^ i * (r * ((A.filter (fun a => ∀ b ∈ W, ¬ good a b)).filter (fun a => ¬ good a b)).card) := by
            ring
        _ ≤ r ^ i * ((r - 1) * (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).card) := Nat.mul_le_mul_left _ h5
        _ = (r - 1) * (r ^ i * (A.filter (fun a => ∀ b ∈ W, ¬ good a b)).card) := by ring
        _ ≤ (r - 1) * ((r - 1) ^ i * A.card) := Nat.mul_le_mul_left _ hle
        _ = (r - 1) ^ (i + 1) * A.card := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨W, by omega, ?_⟩
      rw [hne]
      simp

theorem two_pow_self (m : ℕ) : 2 * m ^ (m + 1) ≤ (m + 1) ^ (m + 1) := by
  have key : ∀ k : ℕ, m ^ (k + 1) + k * m ^ k ≤ m * (m + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc m ^ (k + 1 + 1) + (k + 1) * m ^ (k + 1) ≤ (m + 1) * (m ^ (k + 1) + k * m ^ k) := by ring_nf; nlinarith [Nat.zero_le (k * m ^ k)]
        _ ≤ (m + 1) * (m * (m + 1) ^ k) := Nat.mul_le_mul_left _ ih
        _ = m * (m + 1) ^ (k + 1) := by ring
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have h1 := key (m + 1)
    have h2 : m * (2 * m ^ (m + 1)) ≤ m * (m + 1) ^ (m + 1) := by
      calc m * (2 * m ^ (m + 1)) = m ^ (m + 1 + 1) + m * m ^ (m + 1) := by ring
        _ ≤ m ^ (m + 1 + 1) + (m + 1) * m ^ (m + 1) := by nlinarith [Nat.zero_le (m ^ (m + 1))]
        _ ≤ m * (m + 1) ^ (m + 1) := h1
    exact Nat.le_of_mul_le_mul_left h2 h

/-- **Covering.** Fewer than `2 ^ j` elements, each with a `1 / r` part of the points good: `r j` points
serve them all. -/
theorem cover (r : ℕ) (hr : 1 ≤ r) [Nonempty Ω] : ∀ (j : ℕ) (A : Finset Λ), A.card < 2 ^ j →
    (∀ a ∈ A, Fintype.card Ω ≤ r * (univ.filter (fun b => good a b)).card) →
    ∃ W : Finset Ω, W.card ≤ r * j ∧ ∀ a ∈ A, ∃ b ∈ W, good a b := by
  intro j
  induction j with
  | zero =>
    intro A hA _
    have : A = ∅ := Finset.card_eq_zero.1 (by simpa using hA)
    exact ⟨∅, by simp, fun a ha => by rw [this] at ha; exact absurd ha (Finset.notMem_empty _)⟩
  | succ j ih =>
    intro A hA h
    obtain ⟨W1, hW1, hle⟩ := shrink good r hr A h r
    have h2 := two_pow_self (r - 1)
    have e : r - 1 + 1 = r := by omega
    rw [e] at h2
    have hpos : 0 < r ^ r := Nat.pow_pos (by omega)
    have hhalf : 2 * (A.filter (fun a => ∀ b ∈ W1, ¬ good a b)).card ≤ A.card := by
      have h3 : r ^ r * (2 * (A.filter (fun a => ∀ b ∈ W1, ¬ good a b)).card) ≤ r ^ r * A.card := by
        calc r ^ r * (2 * (A.filter (fun a => ∀ b ∈ W1, ¬ good a b)).card)
            = 2 * (r ^ r * (A.filter (fun a => ∀ b ∈ W1, ¬ good a b)).card) := by ring
          _ ≤ 2 * ((r - 1) ^ r * A.card) := Nat.mul_le_mul_left _ hle
          _ = (2 * (r - 1) ^ r) * A.card := by ring
          _ ≤ r ^ r * A.card := Nat.mul_le_mul_right _ h2
      exact Nat.le_of_mul_le_mul_left h3 hpos
    obtain ⟨W2, hW2, hcov⟩ := ih (A.filter (fun a => ∀ b ∈ W1, ¬ good a b)) (by
      rw [pow_succ] at hA; omega) (fun a ha => h a (Finset.mem_filter.1 ha).1)
    refine ⟨W1 ∪ W2, le_trans (Finset.card_union_le _ _) (by rw [Nat.mul_succ]; omega), fun a ha => ?_⟩
    by_cases hc : ∀ b ∈ W1, ¬ good a b
    · obtain ⟨b, hb, hg⟩ := hcov a (Finset.mem_filter.2 ⟨ha, hc⟩)
      exact ⟨b, Finset.mem_union_right _ hb, hg⟩
    · push_neg at hc
      obtain ⟨b, hb, hg⟩ := hc
      exact ⟨b, Finset.mem_union_left _ hb, hg⟩

end cover


/-!
# Random weights: a nonzero sum over colourings for most weights
-/



open Finset

section weights

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A linear form with a nonzero coefficient vanishes on at most a `1 / |F|` part of the points. -/
theorem lin_zero {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → F) (c0 : ι) (ha : a c0 ≠ 0) :
    Fintype.card F * (univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).card ≤ Fintype.card (ι → F) := by
  have hform : ∀ (w : ι → F) (t : F), ∑ c, Function.update w c0 (w c0 + t) c * a c =
      ∑ c, w c * a c + t * a c0 := by
    intro w t
    have e : ∀ c, Function.update w c0 (w c0 + t) c * a c = w c * a c + (if c = c0 then t * a c else 0) := by
      intro c
      by_cases hc : c = c0
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_22
      · subst hc; simp; ring
      · simp [Function.update_of_ne hc, hc]
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ c0 (fun c => t * a c)]
    simp
  have hdis : ∀ t ∈ (univ : Finset F), ∀ t' ∈ (univ : Finset F), t ≠ t' →
      Disjoint ((univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).image
        (fun w => Function.update w c0 (w c0 + t)))
      ((univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).image
        (fun w => Function.update w c0 (w c0 + t'))) := by
    intro t _ t' _ htt
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨w', hw', he⟩ := Finset.mem_image.1 hu'
    have h1 := hform w t
    have h2 := hform w' t'
    rw [(Finset.mem_filter.1 hw).2, zero_add] at h1
    rw [(Finset.mem_filter.1 hw').2, zero_add, he, h1] at h2
    exact htt (mul_right_cancel₀ ha h2)
  have hcard : ∀ t : F, ((univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).image
      (fun w => Function.update w c0 (w c0 + t))).card =
      (univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).card := by
    intro t
    apply Finset.card_image_of_injective
    intro w w' h
    funext c
    by_cases hc : c = c0
    · subst hc
      have := congrFun h c
      simpa using this
    · have := congrFun h c
      simpa [Function.update_of_ne hc] using this
  have h3 := Finset.card_le_univ ((univ : Finset F).biUnion (fun t =>
    (univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).image (fun w => Function.update w c0 (w c0 + t))))
  rw [Finset.card_biUnion hdis] at h3
  simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
  exact h3

private theorem wm__gh_jkivilin_03198308_22 : True := trivial

theorem lin_good {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → F) (c0 : ι) (ha : a c0 ≠ 0) :
    (Fintype.card F - 1) * Fintype.card (ι → F) ≤
      Fintype.card F * (univ.filter (fun w : ι → F => ∑ c, w c * a c ≠ 0)).card := by
  have h1 := lin_zero a c0 ha
  have h2 : (univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).card +
      (univ.filter (fun w : ι → F => ∑ c, w c * a c ≠ 0)).card = Fintype.card (ι → F) := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
    · congr 1
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro w h h'
      exact (Finset.mem_filter.1 h').2 (Finset.mem_filter.1 h).2
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  generalize (univ.filter (fun w : ι → F => ∑ c, w c * a c = 0)).card = z at h1 h2
  generalize (univ.filter (fun w : ι → F => ∑ c, w c * a c ≠ 0)).card = y at h2 ⊢
  generalize Fintype.card (ι → F) = T at h1 h2 ⊢
  generalize Fintype.card F = q at h1 hq ⊢
  subst h2
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- The weights of the first vertex and of the others. -/
def consE (F : Type) (n : ℕ) : (Fin 3 → F) × (Fin n → Fin 3 → F) ≃ (Fin (n + 1) → Fin 3 → F) where
  toFun z := Fin.cons (α := fun _ => Fin 3 → F) z.1 z.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv z := by simp
  right_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **Most weights are good.** If the set of colourings is not empty, the sum over it of the products of
the weights is nonzero for at least a `((q - 1) / q) ^ n` part of all weights. -/
theorem good_count : ∀ (n : ℕ) (Fs : Finset (Fin n → Fin 3)), Fs.Nonempty →
    (Fintype.card F - 1) ^ n * Fintype.card F ^ (3 * n) ≤
      Fintype.card F ^ n * (univ.filter (fun w : Fin n → Fin 3 → F => ∑ f ∈ Fs, ∏ v, w v (f v) ≠ 0)).card := by
  intro n
  induction n with
  | zero =>
    intro Fs hne
    have h1 : ∀ w : Fin 0 → Fin 3 → F, ∑ f ∈ Fs, ∏ v, w v (f v) ≠ 0 := by
      intro w
      have hc : Fs.card = 1 := by
        apply le_antisymm
        · exact Finset.card_le_one.2 (fun a _ b _ => Subsingleton.elim a b)
        · exact Finset.card_pos.2 hne
      simp [hc]
    have h2 : (univ.filter (fun w : Fin 0 → Fin 3 → F => ∑ f ∈ Fs, ∏ v, w v (f v) ≠ 0)).card = 1 := by
      rw [Finset.filter_true_of_mem (fun w _ => h1 w)]
      simp
    rw [h2]
    simp
  | succ n ih =>
    intro Fs hne
    obtain ⟨f0, hf0⟩ := hne
    -- the colourings that start as f0 does, without their first vertex
    have hFs' : ((Fs.filter (fun f => f 0 = f0 0)).image (fun f => fun v : Fin n => f v.succ)).Nonempty :=
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hf0, rfl⟩)⟩
    have hih := ih _ hFs'
    have hinj : Set.InjOn (fun f : Fin (n + 1) → Fin 3 => fun v : Fin n => f v.succ)
        (Fs.filter (fun f => f 0 = f0 0) : Finset (Fin (n + 1) → Fin 3)) := by
      intro f hf g hg hfg
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
      funext v
      refine Fin.cases ?_ (fun i => ?_) v
      · rw [h1, h2]
      · exact congrFun hfg i
    -- the sum, by the colour of the first vertex
    have hpoly : ∀ (w0 : Fin 3 → F) (w' : Fin n → Fin 3 → F),
        ∑ f ∈ Fs, ∏ v, (Fin.cons w0 w' : Fin (n + 1) → Fin 3 → F) v (f v) =
        ∑ c : Fin 3, w0 c * ∑ f ∈ Fs.filter (fun f => f 0 = c), ∏ v : Fin n, w' v (f v.succ) := by
      intro w0 w'
      rw [← Finset.sum_fiberwise Fs (fun f => f 0)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [(Finset.mem_filter.1 hf).2]
    -- the count
    have hcount : (univ.filter (fun w : Fin (n + 1) → Fin 3 → F => ∑ f ∈ Fs, ∏ v, w v (f v) ≠ 0)).card =
        ∑ w' : Fin n → Fin 3 → F, (univ.filter (fun w0 : Fin 3 → F =>
          ∑ f ∈ Fs, ∏ v, (Fin.cons w0 w' : Fin (n + 1) → Fin 3 → F) v (f v) ≠ 0)).card := by
      simp only [Finset.card_filter]
      rw [← Equiv.sum_comp (consE F n), Fintype.sum_prod_type_right]
      rfl
    rw [hcount]
    have hterm : ∀ w' ∈ univ.filter (fun w' : Fin n → Fin 3 → F =>
        ∑ f ∈ (Fs.filter (fun f => f 0 = f0 0)).image (fun f => fun v : Fin n => f v.succ),
          ∏ v, w' v (f v) ≠ 0),
        (Fintype.card F - 1) * Fintype.card F ^ 3 ≤ Fintype.card F * (univ.filter (fun w0 : Fin 3 → F =>
          ∑ f ∈ Fs, ∏ v, (Fin.cons w0 w' : Fin (n + 1) → Fin 3 → F) v (f v) ≠ 0)).card := by
      intro w' hw'
      have hne' := (Finset.mem_filter.1 hw').2
      rw [Finset.sum_image hinj] at hne'
      have := lin_good (fun c : Fin 3 => ∑ f ∈ Fs.filter (fun f => f 0 = c), ∏ v : Fin n, w' v (f v.succ))
        (f0 0) hne'
      simp only [Fintype.card_fun, Fintype.card_fin] at this
      simp_rw [hpoly]
      exact this
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
    have hsub : ∑ w' ∈ univ.filter (fun w' : Fin n → Fin 3 → F =>
        ∑ f ∈ (Fs.filter (fun f => f 0 = f0 0)).image (fun f => fun v : Fin n => f v.succ),
          ∏ v, w' v (f v) ≠ 0), (univ.filter (fun w0 : Fin 3 → F =>
          ∑ f ∈ Fs, ∏ v, (Fin.cons w0 w' : Fin (n + 1) → Fin 3 → F) v (f v) ≠ 0)).card ≤
        ∑ w' : Fin n → Fin 3 → F, (univ.filter (fun w0 : Fin 3 → F =>
          ∑ f ∈ Fs, ∏ v, (Fin.cons w0 w' : Fin (n + 1) → Fin 3 → F) v (f v) ≠ 0)).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    generalize (univ.filter (fun w' : Fin n → Fin 3 → F =>
        ∑ f ∈ (Fs.filter (fun f => f 0 = f0 0)).image (fun f => fun v : Fin n => f v.succ),
          ∏ v, w' v (f v) ≠ 0)).card = g' at hih hsum
    generalize ∑ w' ∈ univ.filter (fun w' : Fin n → Fin 3 → F =>
        ∑ f ∈ (Fs.filter (fun f => f 0 = f0 0)).image (fun f => fun v : Fin n => f v.succ),
          ∏ v, w' v (f v) ≠ 0), (univ.filter (fun w0 : Fin 3 → F =>
          ∑ f ∈ Fs, ∏ v, (Fin.cons w0 w' : Fin (n + 1) → Fin 3 → F) v (f v) ≠ 0)).card = S1 at hsum hsub
    generalize ∑ w' : Fin n → Fin 3 → F, (univ.filter (fun w0 : Fin 3 → F =>
          ∑ f ∈ Fs, ∏ v, (Fin.cons w0 w' : Fin (n + 1) → Fin 3 → F) v (f v) ≠ 0)).card = S2 at hsub ⊢
    generalize Fintype.card F = q at hih hsum ⊢
    calc (q - 1) ^ (n + 1) * q ^ (3 * (n + 1)) = ((q - 1) ^ n * q ^ (3 * n)) * ((q - 1) * q ^ 3) := by ring
      _ ≤ (q ^ n * g') * ((q - 1) * q ^ 3) := Nat.mul_le_mul_right _ hih
      _ = q ^ n * (g' * ((q - 1) * q ^ 3)) := by ring
      _ ≤ q ^ n * (q * S1) := Nat.mul_le_mul_left _ hsum
      _ ≤ q ^ n * (q * S2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)
      _ = q ^ (n + 1) * S2 := by ring

end weights




section t4arith

theorem bern4 (E : ℕ) : 4 ^ E * (4 + E) ≤ 4 * 5 ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    have h1 : (4 : ℕ) ^ (E + 1) = 4 * 4 ^ E := pow_succ' 4 E
    have h2 : (5 : ℕ) ^ (E + 1) = 5 * 5 ^ E := pow_succ' 5 E
    rw [h1, h2]
    nlinarith [ih, Nat.zero_le (4 ^ E * E), Nat.zero_le (4 ^ E)]

theorem pow_down (a m : ℕ) : (a + 1) ^ (m + 1) ≤ (a + 1) * a ^ m + m * (a + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : (a + 1) ^ (m + 1 + 1) = (a + 1) * (a + 1) ^ (m + 1) := pow_succ' _ _
    have e2 : a ^ (m + 1) = a * a ^ m := pow_succ' _ _
    have e3 : (a + 1) ^ (m + 1) = (a + 1) * (a + 1) ^ m := pow_succ' _ _
    rw [e1, e2]
    rw [e3] at ih ⊢
    generalize (a + 1) ^ m = P at ih ⊢
    generalize a ^ m = Q at ih ⊢
    nlinarith [Nat.mul_le_mul_left a ih, Nat.zero_le (m * P), Nat.zero_le P, Nat.zero_le (a * Q)]

/-- For `q ≥ 8 k`: `(q / (q - 1)) ^ (4 k) ≤ 2`. -/
theorem two_ge (q k : ℕ) (hq : 8 * k ≤ q) (hq1 : 2 ≤ q) : q ^ (4 * k) ≤ 2 * (q - 1) ^ (4 * k) := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  have h := pow_down a (4 * k)
  rw [Nat.add_sub_cancel]
  have e1 : (a + 1) ^ (4 * k + 1) = (a + 1) * (a + 1) ^ (4 * k) := pow_succ' _ _
  rw [e1] at h
  have h2 : 2 * (4 * k * (a + 1) ^ (4 * k)) ≤ (a + 1) * (a + 1) ^ (4 * k) := by
    calc 2 * (4 * k * (a + 1) ^ (4 * k)) = (8 * k) * (a + 1) ^ (4 * k) := by ring
      _ ≤ (a + 1) * (a + 1) ^ (4 * k) := Nat.mul_le_mul_right _ hq
  have h3 : (a + 1) * (a + 1) ^ (4 * k) ≤ (a + 1) * (2 * a ^ (4 * k)) := by
    generalize (a + 1) ^ (4 * k) = P at h h2 ⊢
    generalize a ^ (4 * k) = Q at h ⊢
    nlinarith
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-- So `(q / (q - 1)) ^ n ≤ 2 ^ (n / (4 k) + 1)`. -/
theorem ratio_pow (q k : ℕ) (hk : 1 ≤ k) (hq : 8 * k ≤ q) (hq1 : 2 ≤ q) :
    ∀ n : ℕ, q ^ n ≤ 2 ^ (n / (4 * k) + 1) * (q - 1) ^ n := by
  have h2 := two_ge q k hq hq1
  have hpos : 0 < q - 1 := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4 * k
    · rw [Nat.div_eq_of_lt hn]
      have e : 4 * k = n + (4 * k - n) := by omega
      have h3 : q ^ n * (q - 1) ^ (4 * k - n) ≤ (2 * (q - 1) ^ n) * (q - 1) ^ (4 * k - n) := by
        calc q ^ n * (q - 1) ^ (4 * k - n) ≤ q ^ n * q ^ (4 * k - n) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = q ^ (4 * k) := by rw [← pow_add, ← e]
          _ ≤ 2 * (q - 1) ^ (4 * k) := h2
          _ = (2 * (q - 1) ^ n) * (q - 1) ^ (4 * k - n) := by rw [mul_assoc, ← pow_add, ← e]
      have := Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos hpos)
      simpa using this
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 * k := ⟨n - 4 * k, by omega⟩
      have h3 := ih m (by omega)
      have e1 : (m + 4 * k) / (4 * k) = m / (4 * k) + 1 := Nat.add_div_right _ (by omega)
      rw [e1]
      calc q ^ (m + 4 * k) = q ^ m * q ^ (4 * k) := pow_add _ _ _
        _ ≤ (2 ^ (m / (4 * k) + 1) * (q - 1) ^ m) * (2 * (q - 1) ^ (4 * k)) := Nat.mul_le_mul h3 h2
        _ = 2 ^ (m / (4 * k) + 1 + 1) * (q - 1) ^ (m + 4 * k) := by
            rw [pow_succ 2 (m / (4 * k) + 1), pow_add (q - 1)]; ring

theorem Nd_ge_self (d : ℕ) : d + 4 ≤ Nd d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => show d + 1 + 4 ≤ (3 * Nd d - 1) / 2; omega

/-- The depth of balancing that `s` leaves need, in the form used: `K ^ (4 + d) ≤ K ^ 5 s ^ E`. -/
theorem depth_bound (K E s : ℕ) (hK : 4 ^ E * K ≤ 5 ^ E) (hK1 : 1 ≤ K) (hs : 1 ≤ s) :
    ∃ d : ℕ, s ≤ Nd d ∧ K ^ (4 + d) ≤ K ^ 5 * s ^ E := by
  classical
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_23
  have hex : ∃ d, s ≤ Nd d := ⟨s, by have := Nd_ge_self s; omega⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    calc K ^ (4 + 0) = K ^ 4 * 1 := by ring
      _ ≤ K ^ 4 * (K * s ^ E) := Nat.mul_le_mul_left _ (Nat.mul_pos hK1 (Nat.pow_pos hs))
      _ = K ^ 5 * s ^ E := by ring
  · obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ s ≤ Nd d := Nat.find_min hex (by omega)
    have hgrow := Nd_grow d
    have h1 : 5 ^ d ≤ 4 ^ d * s := by
      have : 4 ^ d * Nd d ≤ 4 ^ d * s := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : (4 ^ E * K) ^ d ≤ (5 ^ E) ^ d := Nat.pow_le_pow_left hK d
    have h3 : (5 ^ d) ^ E ≤ (4 ^ d * s) ^ E := Nat.pow_le_pow_left h1 E
    have h4 : (4 ^ d) ^ E * K ^ d ≤ (4 ^ d) ^ E * s ^ E := by
      calc (4 ^ d) ^ E * K ^ d = (4 ^ E * K) ^ d := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d E]
        _ ≤ (5 ^ E) ^ d := h2
        _ = (5 ^ d) ^ E := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (4 ^ d * s) ^ E := h3
        _ = (4 ^ d) ^ E * s ^ E := by rw [mul_pow]
    have h5 : K ^ d ≤ s ^ E := Nat.le_of_mul_le_mul_left h4 (by positivity)
    rw [hd]
    calc K ^ (4 + (d + 1)) = K ^ 5 * K ^ d := by ring
      _ ≤ K ^ 5 * s ^ E := Nat.mul_le_mul_left _ h5

end t4arith


/-!
# T4: De Morgan formulas for list colouring with `C 2 ^ (n / k)` leaves
-/



open Finset PEqualNP.MetaComplexity

section t4

variable {n q : ℕ}

/-- The inputs with weights: the weight of (vertex, colour) if the list allows it, else 0. -/
def xW (L : Fin (n * 3) → Bool) (w : Fin n → Fin 3 → ZMod q) : Fin n × Fin 3 → ZMod q :=
  fun i => if L (finProdFinEquiv i) = true then w i.1 i.2 else 0

/-- The proper colourings from the lists. -/
def okSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Fin (n * 3) → Bool) : Finset (Fin n → Fin 3) :=
  univ.filter (fun f => (∀ u v, G.Adj u v → f u ≠ f v) ∧ ∀ v, L (finProdFinEquiv (v, f v)) = true)

private theorem wm__gh_jkivilin_03198308_23 : True := trivial

theorem wsum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Fin (n * 3) → Bool)
    (w : Fin n → Fin 3 → ZMod q) :
    (∑ f : Fin n → Fin 3, (if ∀ u v, G.Adj u v → f u ≠ f v then ∏ v, xW L w (v, f v) else 0)) =
      ∑ f ∈ okSet G L, ∏ v, w v (f v) := by
  unfold okSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : ∏ v, xW L w (v, f v) = if ∀ v, L (finProdFinEquiv (v, f v)) = true then ∏ v, w v (f v) else 0 := by
    unfold xW
    rw [Finset.prod_ite_zero]
    simp
  rw [this]
  by_cases h1 : ∀ u v, G.Adj u v → f u ≠ f v
  · by_cases h2 : ∀ v, L (finProdFinEquiv (v, f v)) = true
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

theorem ind_var (w : Fin n → Fin 3 → ZMod q) (i : Fin n × Fin 3) :
    IndL (fun L : Fin (n * 3) → Bool => xW L w i) 2 := by
  intro a
  by_cases h1 : w i.1 i.2 = a
  · by_cases h0 : (0 : ZMod q) = a
    · have e : (fun L : Fin (n * 3) → Bool => decide (xW L w i = a)) = fun _ => true := by
        funext L
        unfold xW
        cases L (finProdFinEquiv i) <;> simp [h1, h0]
      rw [e]; exact hls_const (finProdFinEquiv i) true
    · have e : (fun L : Fin (n * 3) → Bool => decide (xW L w i = a)) =
          fun L => if true then L (finProdFinEquiv i) else !L (finProdFinEquiv i) := by
        funext L
        unfold xW
        cases L (finProdFinEquiv i) <;> simp [h1, h0]
      rw [e]; exact hls_mono (hls_lit _ true) (by norm_num)
  · by_cases h0 : (0 : ZMod q) = a
    · have e : (fun L : Fin (n * 3) → Bool => decide (xW L w i = a)) =
          fun L => if false then L (finProdFinEquiv i) else !L (finProdFinEquiv i) := by
        funext L
        unfold xW
        cases L (finProdFinEquiv i) <;> simp [h1, h0]
      rw [e]; exact hls_mono (hls_lit _ false) (by norm_num)
    · have e : (fun L : Fin (n * 3) → Bool => decide (xW L w i = a)) = fun _ => false := by
        funext L
        unfold xW
        cases L (finProdFinEquiv i) <;> simp [h1, h0]
      rw [e]; exact hls_const (finProdFinEquiv i) false

end t4




open Finset PEqualNP.MetaComplexity

section t4main

/-- Not zero, from the indicators. -/
theorem ind_ne {q N : ℕ} [Fact q.Prime] (i0 : Fin N) {F : (Fin N → Bool) → ZMod q} {s : ℕ} (h : IndL F s)
    (hs : 2 ≤ s) : HasLeafSize N (fun L => decide (F L ≠ 0)) ((q + 1) * s) := by
  have e : (fun L => decide (F L ≠ 0)) = fun L => (Finset.univ : Finset (ZMod q)).toList.any
      fun a => decide (a ≠ 0) && decide (F L = a) := by
    funext L
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    constructor
    · intro hne
      exact ⟨F L, by simp, by simp [hne]⟩
    · rintro ⟨a, -, ha⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha
      rw [ha.2]
      exact ha.1
  rw [e]
  have hlen : (Finset.univ : Finset (ZMod q)).toList.length = q := by
    rw [Finset.length_toList, Finset.card_univ, ZMod.card]
  have := hls_any i0 (Finset.univ : Finset (ZMod q)).toList
    (fun a L => decide (a ≠ 0) && decide (F L = a)) s hs (fun a _ => by
      by_cases ha : a = 0
      · have e2 : (fun L => decide (a ≠ 0) && decide (F L = a)) = fun _ => false := by
          funext L
          simp [ha]
        rw [e2]
        exact hls_mono (hls_const i0 false) hs
      · have e2 : (fun L => decide (a ≠ 0) && decide (F L = a)) = fun L => decide (F L = a) := by
          funext L
          simp [ha]
        rw [e2]
        exact h a)
  rw [hlen] at this
  exact this

theorem mem_okSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Fin (n * 3) → Bool)
    (f : Fin n → Fin 3) : f ∈ okSet G L ↔
      (∀ u v, G.Adj u v → f u ≠ f v) ∧ ∀ v, L (finProdFinEquiv (v, f v)) = true := by
  unfold okSet
  simp

theorem t4_size (k q E C0 n S c : ℕ) (hk : 1 ≤ k) (hE : 1 ≤ E)
    (hS : S ≤ (2 * (q + 1)) ^ 5 * (C0 * 2 ^ (n / (4 * k * E))) ^ E)
    (hc : c ≤ 2 ^ (n / (4 * k) + 1) * (3 * n + 1)) :
    (c + 1) * ((q + 1) * S) ≤ 1728 * k ^ 2 * (q + 1) * (2 * (q + 1)) ^ 5 * C0 ^ E * 2 ^ (n / k) := by
  have h4k : 0 < 4 * k := by omega
  have h1 : n / (4 * k * E) * E ≤ n / (4 * k) := by
    rw [Nat.le_div_iff_mul_le h4k]
    calc n / (4 * k * E) * E * (4 * k) = n / (4 * k * E) * (4 * k * E) := by ring
      _ ≤ n := Nat.div_mul_le_self _ _
  have h2 : (C0 * 2 ^ (n / (4 * k * E))) ^ E ≤ C0 ^ E * 2 ^ (n / (4 * k)) := by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h1)
  have h3 : 3 * n + 1 ≤ 432 * k ^ 2 * 2 ^ (n / (4 * k)) := by
    have hsq := sq_bound n (2 * k) (by omega)
    have h6 : 2 ^ (n / (3 * (2 * k))) ≤ 2 ^ (n / (4 * k)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_left (by omega) h4k)
    have h7 : 3 * n + 1 ≤ 3 * (n + 1) ^ 2 := by nlinarith
    calc 3 * n + 1 ≤ 3 * (n + 1) ^ 2 := h7
      _ ≤ 3 * (36 * (2 * k) ^ 2 * 2 ^ (n / (3 * (2 * k)))) := Nat.mul_le_mul_left _ hsq
      _ ≤ 3 * (36 * (2 * k) ^ 2 * 2 ^ (n / (4 * k))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6)
      _ = 432 * k ^ 2 * 2 ^ (n / (4 * k)) := by ring
  have h4 : 2 ^ (n / (4 * k)) * 2 ^ (n / (4 * k)) * 2 ^ (n / (4 * k)) ≤ 2 ^ (n / k) := by
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h := Nat.div_mul_le_self n (4 * k)
    generalize n / (4 * k) = a at h ⊢
    nlinarith [Nat.zero_le (a * k)]
  have hp : 1 ≤ 2 ^ (n / (4 * k) + 1) * (3 * n + 1) := Nat.mul_pos (by positivity) (by omega)
  have h5 : c + 1 ≤ 4 * 2 ^ (n / (4 * k)) * (432 * k ^ 2 * 2 ^ (n / (4 * k))) := by
    calc c + 1 ≤ 2 * (2 ^ (n / (4 * k) + 1) * (3 * n + 1)) := by omega
      _ = 4 * 2 ^ (n / (4 * k)) * (3 * n + 1) := by rw [pow_succ]; ring
      _ ≤ 4 * 2 ^ (n / (4 * k)) * (432 * k ^ 2 * 2 ^ (n / (4 * k))) := Nat.mul_le_mul_left _ h3
  calc (c + 1) * ((q + 1) * S)
      ≤ (4 * 2 ^ (n / (4 * k)) * (432 * k ^ 2 * 2 ^ (n / (4 * k)))) *
        ((q + 1) * ((2 * (q + 1)) ^ 5 * (C0 ^ E * 2 ^ (n / (4 * k))))) :=
        Nat.mul_le_mul h5 (Nat.mul_le_mul_left _ (le_trans hS (Nat.mul_le_mul_left _ h2)))
    _ = 1728 * k ^ 2 * (q + 1) * (2 * (q + 1)) ^ 5 * C0 ^ E *
        (2 ^ (n / (4 * k)) * 2 ^ (n / (4 * k)) * 2 ^ (n / (4 * k))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h4

/-- **T4.** List 3-colouring of graphs of bounded degree has De Morgan formulas with `C 2 ^ (n / k)`
leaves, for every `k`. -/
theorem T4 (D k : ℕ) (hk : 1 ≤ k) : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    1 ≤ n → (∀ v, G.degree v ≤ D) → HasLeafSize (n * 3) (colFn G) (C * 2 ^ (n / k)) := by
  obtain ⟨q, hq8, hqp⟩ := Nat.exists_infinite_primes (8 * k + 3)
  haveI : Fact q.Prime := ⟨hqp⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    have h3 := (ZMod.natCast_eq_zero_iff 2 q).1 h'
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  haveI : Invertible (2 : ZMod q) := invertibleOfNonzero h2ne
  have hE : 1 ≤ 4 * (2 * (q + 1)) := by omega
  have hKE : 4 ^ (4 * (2 * (q + 1))) * (2 * (q + 1)) ≤ 5 ^ (4 * (2 * (q + 1))) := by
    have hb := bern4 (4 * (2 * (q + 1)))
    have : 4 * (4 ^ (4 * (2 * (q + 1))) * (2 * (q + 1))) ≤ 4 ^ (4 * (2 * (q + 1))) * (4 + 4 * (2 * (q + 1))) := by
      calc 4 * (4 ^ (4 * (2 * (q + 1))) * (2 * (q + 1)))
          = 4 ^ (4 * (2 * (q + 1))) * (4 * (2 * (q + 1))) := by ring
        _ ≤ 4 ^ (4 * (2 * (q + 1))) * (4 + 4 * (2 * (q + 1))) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨C0, hC0⟩ := T0a D (4 * k * (4 * (2 * (q + 1)))) (Nat.mul_pos (by omega) (by omega))
  refine ⟨1728 * k ^ 2 * (q + 1) * (2 * (q + 1)) ^ 5 * C0 ^ (4 * (2 * (q + 1))), fun n G _ hn hdeg => ?_⟩
  obtain ⟨p, hp, hev⟩ := hC0 n G hdeg
  have i0 : Fin (n * 3) := ⟨0, by omega⟩
  obtain ⟨d, hd1, hd2⟩ := depth_bound (2 * (q + 1)) (4 * (2 * (q + 1))) p.lv hKE (by omega) p.lv_pos
  have hS : (2 * (q + 1)) ^ (4 + d) ≤ (2 * (q + 1)) ^ 5 *
      (C0 * 2 ^ (n / (4 * k * (4 * (2 * (q + 1)))))) ^ (4 * (2 * (q + 1))) :=
    le_trans hd2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans p.lv_le_size hp) _))
  have hK2 : 2 ≤ (2 * (q + 1)) ^ (4 + d) := by
    calc 2 ≤ 2 * (q + 1) := by omega
      _ = (2 * (q + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (q + 1)) ^ (4 + d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hind : ∀ w : Fin n → Fin 3 → ZMod q,
      HasLeafSize (n * 3) (fun L => decide (p.eval (xW L w) ≠ 0)) ((q + 1) * (2 * (q + 1)) ^ (4 + d)) :=
    fun w => ind_ne i0 (spira i0 (fun L => xW L w) (ind_var w) d p hd1) hK2
  have hA : (univ.filter (fun L : Fin (n * 3) → Bool => (okSet G L).Nonempty)).card < 2 ^ (3 * n + 1) := by
    calc (univ.filter (fun L : Fin (n * 3) → Bool => (okSet G L).Nonempty)).card
        ≤ Fintype.card (Fin (n * 3) → Bool) := Finset.card_le_univ _
      _ = 2 ^ (n * 3) := by simp
      _ < 2 ^ (3 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcard : Fintype.card (Fin n → Fin 3 → ZMod q) = q ^ (3 * n) := by
    simp [ZMod.card, ← pow_mul]
  have hgood : ∀ L ∈ univ.filter (fun L : Fin (n * 3) → Bool => (okSet G L).Nonempty),
      Fintype.card (Fin n → Fin 3 → ZMod q) ≤ 2 ^ (n / (4 * k) + 1) *
        (univ.filter (fun w : Fin n → Fin 3 → ZMod q => ∑ f ∈ okSet G L, ∏ v, w v (f v) ≠ 0)).card := by
    intro L hL
    have hc := good_count (F := ZMod q) n (okSet G L) (Finset.mem_filter.1 hL).2
    rw [ZMod.card] at hc
    have hr := ratio_pow q k hk (by omega) (by omega) n
    rw [hcard]
    generalize (univ.filter (fun w : Fin n → Fin 3 → ZMod q => ∑ f ∈ okSet G L, ∏ v, w v (f v) ≠ 0)).card = g
      at hc ⊢
    have h3 : q ^ n * q ^ (3 * n) ≤ q ^ n * (2 ^ (n / (4 * k) + 1) * g) := by
      calc q ^ n * q ^ (3 * n) ≤ (2 ^ (n / (4 * k) + 1) * (q - 1) ^ n) * q ^ (3 * n) :=
            Nat.mul_le_mul_right _ hr
        _ = 2 ^ (n / (4 * k) + 1) * ((q - 1) ^ n * q ^ (3 * n)) := by ring
        _ ≤ 2 ^ (n / (4 * k) + 1) * (q ^ n * g) := Nat.mul_le_mul_left _ hc
        _ = q ^ n * (2 ^ (n / (4 * k) + 1) * g) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega))
  obtain ⟨W, hW, hcov⟩ := cover
    (fun (L : Fin (n * 3) → Bool) (w : Fin n → Fin 3 → ZMod q) => ∑ f ∈ okSet G L, ∏ v, w v (f v) ≠ 0)
    (2 ^ (n / (4 * k) + 1)) Nat.one_le_two_pow (3 * n + 1) _ hA hgood
  have hfin := hls_any i0 W.toList (fun w L => decide (p.eval (xW L w) ≠ 0))
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_24
    ((q + 1) * (2 * (q + 1)) ^ (4 + d))
    (le_trans hK2 (Nat.le_mul_of_pos_left _ (by omega))) (fun w _ => hind w)
  rw [Finset.length_toList] at hfin
  have e : colFn G = fun L => W.toList.any fun w => decide (p.eval (xW L w) ≠ 0) := by
    funext L
    show decide (∃ f : Fin n → Fin 3, (∀ u v, G.Adj u v → f u ≠ f v) ∧
      ∀ v, L (finProdFinEquiv (v, f v)) = true) = _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨w, hw, hg⟩ := hcov L (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨f, (mem_okSet G L f).2 hf⟩⟩)
      refine ⟨w, Finset.mem_toList.2 hw, ?_⟩
      rw [decide_eq_true_eq, hev (ZMod q) (xW L w), wsum]
      exact hg
    · rintro ⟨w, -, hw⟩
      rw [decide_eq_true_eq, hev (ZMod q) (xW L w), wsum] at hw
      have hne : (okSet G L).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [h0] at hw
        simp at hw
      obtain ⟨f, hf⟩ := hne
      exact ⟨f, (mem_okSet G L f).1 hf⟩
  rw [e]
  exact hls_mono hfin (t4_size k q _ C0 n _ _ hk hE hS hW)

end t4main


end SubexpColouring

namespace SliceFn

open PEqualNP.CircuitLowerBounds

/-- Only AND and OR gates, of fan-in at most two, as in Defs/MetaComplexityLgpMono.lean. -/
def Monotone2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private theorem wm__gh_jkivilin_03198308_24 : True := trivial

abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w = run gs w ++ [g.op.eval (g.inputs.map fun i => (run gs w).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

def Avail (B : Set GateOp) (n s : ℕ) (S : Set (Fn n)) : Prop :=
  ∃ gs : List Gate, gs.length ≤ s ∧ (∀ g ∈ gs, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧
    (∀ (j : ℕ) (h : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j) ∧
    ∀ f ∈ S, ∃ i < n + gs.length, ∀ x : Fin n → Bool, (run gs (List.ofFn x)).getD i false = f x

variable {B : Set GateOp} {n s : ℕ} {S : Set (Fn n)}

theorem Avail.weaken {s' : ℕ} {S' : Set (Fn n)} (h : Avail B n s S) (hs : s ≤ s') (hS : S' ⊆ S) : Avail B n s' S' := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  exact ⟨gs, h1.trans hs, h2, h3, fun f hf => h4 f (hS hf)⟩

theorem Avail.inputs (B : Set GateOp) (n : ℕ) : Avail B n 0 {f | ∃ i : Fin n, f = fun x => x i} := by
  refine ⟨[], le_rfl, by simp, by simp, ?_⟩
  rintro f ⟨i, rfl⟩
  exact ⟨i, by simp, fun x => by simp [run, List.getD_eq_getElem?_getD]⟩

/-- One more gate, reading wires that carry the functions listed in `l`. -/
theorem Avail.gate (h : Avail B n s S) (op : GateOp) (hop : op ∈ B) (l : List (Fn n)) (hl : l.length ≤ 2)
    (hlS : ∀ f ∈ l, f ∈ S) : Avail B n (s + 1) (insert (fun x => op.eval (l.map fun f => f x)) S) := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  choose! wire w1 w2 using h4
  let g : Gate := ⟨op, l.map wire⟩
  have old (i : ℕ) (hi : i < n + gs.length) (x : Fin n → Bool) :
      (run (gs ++ [g]) (List.ofFn x)).getD i false = (run gs (List.ofFn x)).getD i false := by
    rw [run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; simpa using hi)]
  refine ⟨gs ++ [g], by simp; omega, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h | h
    · exact h2 g' h
    · rw [List.mem_singleton.mp h]
      exact ⟨hop, by simpa [g] using hl⟩
  · intro j hj i hi
    rcases Nat.lt_or_ge j gs.length with hjl | hjl
    · rw [List.getElem_append_left hjl] at hi
      exact h3 j hjl i hi
    · have e : j = gs.length := by simp at hj; omega
      subst e
      simp only [List.getElem_concat_length, g, List.mem_map] at hi
      obtain ⟨f, hf, rfl⟩ := hi
      exact w1 f (hlS f hf)
  · rintro f (rfl | hf)
    · refine ⟨n + gs.length, by simp, fun x => ?_⟩
      rw [run_snoc, List.getD_append_right _ _ _ _ (by rw [run_length]; simp)]
      simp only [run_length, List.length_ofFn, Nat.sub_self, List.getD_cons_zero, g, List.map_map]
      congr 1
      exact List.map_congr_left fun f hf => w2 f (hlS f hf) x
    · exact ⟨wire f, by have := w1 f hf; simp; omega, fun x => by rw [old _ (w1 f hf), w2 f hf]⟩

theorem Avail.and (h : Avail B n s S) (hB : GateOp.and ∈ B) {f g : Fn n} (hf : f ∈ S) (hg : g ∈ S) :
    Avail B n (s + 1) (insert (fun x => f x && g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [f, g] (by simp) (by simp [hf, hg])

theorem Avail.or (h : Avail B n s S) (hB : GateOp.or ∈ B) {f g : Fn n} (hf : f ∈ S) (hg : g ∈ S) :
    Avail B n (s + 1) (insert (fun x => f x || g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [f, g] (by simp) (by simp [hf, hg])

theorem Avail.not (h : Avail B n s S) (hB : GateOp.not ∈ B) {f : Fn n} (hf : f ∈ S) :
    Avail B n (s + 1) (insert (fun x => !f x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.not hB [f] (by simp) (by simp [hf])

theorem Avail.true (h : Avail B n s S) (hB : GateOp.and ∈ B) : Avail B n (s + 1) (insert (fun _ => Bool.true) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [] (by simp) (by simp)

theorem Avail.false (h : Avail B n s S) (hB : GateOp.or ∈ B) : Avail B n (s + 1) (insert (fun _ => Bool.false) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [] (by simp) (by simp)

/-- Repeat a step of fixed cost. -/
theorem Avail.iterate (A : ℕ → Set (Fn n)) (c m : ℕ) (h : Avail B n s (A 0))
    (step : ∀ k < m, ∀ s, Avail B n s (A k) → Avail B n (s + c) (A (k + 1))) : Avail B n (s + m * c) (A m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := step m (by omega) _ (ih fun k hk => step k (by omega))
    rwa [show s + (m + 1) * c = s + m * c + c by ring]

/-- AND of f and a list: one gate per list entry. -/
theorem Avail.andList (h : Avail B n s S) (hB : GateOp.and ∈ B) (l : List (Fn n)) (f : Fn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : Avail B n (s + l.length) (insert (fun x => f x && l.all fun g => g x) S) := by
  induction l generalizing f s S with
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    have h1 := h.and hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.and_assoc]

/-- OR of f and a list: one gate per list entry. -/
theorem Avail.orList (h : Avail B n s S) (hB : GateOp.or ∈ B) (l : List (Fn n)) (f : Fn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : Avail B n (s + l.length) (insert (fun x => f x || l.any fun g => g x) S) := by
  induction l generalizing f s S with
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    have h1 := h.or hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.or_assoc]

/-- How many of the listed functions are true. -/
def count (l : List (Fn n)) (x : Fin n → Bool) : ℕ := l.countP fun f => f x

/-- At least j of the functions in l, for every j up to e: 2e gates per function, plus two constants. -/
theorem Avail.thr (h : Avail B n s S) (ha : GateOp.and ∈ B) (ho : GateOp.or ∈ B) (l : List (Fn n)) (hl : ∀ f ∈ l, f ∈ S)
    (e : ℕ) : Avail B n (s + 2 + l.length * (2 * e)) (S ∪ {f | ∃ j ≤ e, f = fun x => decide (j ≤ count l x)}) := by
  induction l with
  | nil =>
    refine ((h.true ha).false ho).weaken (by simp) ?_
    rintro f (hf | ⟨j, _, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf)
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · right; left; funext x; simp
      · left; funext x; simp [count]; omega
  | cons f l ih =>
    have h0 := ih fun g hg => hl g (by simp [hg])
    set T := S ∪ {f | ∃ j ≤ e, f = fun x => decide (j ≤ count l x)} with hT
    let A : ℕ → Set (Fn n) := fun k => T ∪ {g | ∃ j, 1 ≤ j ∧ j ≤ k ∧ g = fun x => decide (j ≤ count (f :: l) x)}
    have hf : f ∈ S := hl f (by simp)
    have hA0 : Avail B n (s + 2 + l.length * (2 * e)) (A 0) := by
      refine h0.weaken le_rfl ?_
      rintro g (hg | ⟨j, h1, h2, _⟩)
      · exact hg
      · omega
    have hstep := Avail.iterate A 2 e hA0 (fun k hk s' hk' => by
      have m1 : f ∈ A k := Or.inl (Or.inl hf)
      have m2 : (fun x => decide (k ≤ count l x)) ∈ A k := Or.inl (Or.inr ⟨k, by omega, rfl⟩)
      have m3 : (fun x => decide (k + 1 ≤ count l x)) ∈ A k := Or.inl (Or.inr ⟨k + 1, by omega, rfl⟩)
      have g1 := hk'.and ha m1 m2
      have g2 := g1.or ho (Set.mem_insert_of_mem _ m3) (Set.mem_insert _ _)
      refine g2.weaken (by omega) ?_
      rintro g (hg | ⟨j, h1, h2, rfl⟩)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hg))
      · rcases Nat.lt_or_ge k j with hj | hj
        · have e1 : j = k + 1 := by omega
          subst e1
          left
          funext x
          have key (c : ℕ) (b : Bool) : decide (k + 1 ≤ c + if b = Bool.true then 1 else 0) =
              (decide (k + 1 ≤ c) || (b && decide (k ≤ c))) := by
            cases b
            · simp
            · by_cases h : k ≤ c <;> simp [h]
              omega
          have e1 : count (f :: l) x = count l x + if f x = Bool.true then 1 else 0 := by simp [count, List.countP_cons]
          exact (decide_eq_decide.mpr (by rw [e1])).trans (key (count l x) (f x))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨j, h1, hj, rfl⟩)))
    refine hstep.weaken (by simp only [List.length_cons]; ring_nf; omega) ?_
    rintro g (hg | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl hg)
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact Or.inl (Or.inr ⟨0, by omega, by funext x; simp⟩)
      · exact Or.inr ⟨j, hpos, hj, rfl⟩

/-- The n inputs, as functions. -/
def ins (n : ℕ) : List (Fn n) := (List.finRange n).map fun i => fun x => x i

theorem count_ins (x : Fin n → Bool) : count (ins n) x = (Finset.univ.filter fun i => x i = true).card := by
  rw [count, ins, List.countP_map]
  simp only [Finset.card, Finset.filter, Finset.univ, Fintype.elems, Multiset.filter_coe, Multiset.coe_card]
  rw [List.countP_eq_length_filter]
  simp [Function.comp_def]

theorem Avail.circuit (h : Avail B n s S) {f : Fn n} (hf : f ∈ S) :
    ∃ C : Circuit, C.size ≤ s ∧ (∀ g ∈ C.gates, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧ C.output < n + C.size ∧
      (∀ (j : ℕ) (h : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < n + j) ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  obtain ⟨i, hi, hx⟩ := h4 f hf
  exact ⟨⟨gs, i⟩, h1, h2, hi, h3, hx⟩

theorem Avail.monotone2 (h : Avail {GateOp.and, GateOp.or} n s S) {f : Fn n} (hf : f ∈ S) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, h1, h2, _, _, h5⟩ := h.circuit hf
  exact ⟨C, h2, h1, h5⟩

theorem Avail.hasCircuitSize (h : Avail {GateOp.and, GateOp.or, GateOp.not} n s S) {f : Fn n} (hf : f ∈ S) :
    PEqualNP.MetaComplexity.HasCircuitSize n f s := by
  obtain ⟨C, h1, h2, _, _, h5⟩ := h.circuit hf
  exact ⟨C, h2, h1, h5⟩




open PEqualNP.CircuitLowerBounds

section slice

variable {n : ℕ}

/-- The monotone basis. -/
abbrev Bm : Set GateOp := {GateOp.and, GateOp.or}

/-- The inputs other than `i`, as functions. -/
def oth (i : Fin n) : List (Fn n) := ((List.finRange n).filter (fun t => t ≠ i)).map fun t => fun x => x t
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_25

private theorem wm__gh_jkivilin_03198308_25 : True := trivial

theorem count_oth (i : Fin n) (x : Fin n → Bool) :
    count (oth i) x + (if x i = true then 1 else 0) = count (ins n) x := by
  unfold count oth ins
  rw [List.countP_map, List.countP_map]
  rw [List.countP_eq_countP_filter_add (List.finRange n) _ (fun t => decide (t ≠ i))]
  congr 1
  have h1 : (List.finRange n).filter (fun a => !decide (a ≠ i)) = [i] := by
    have h2 : (List.finRange n).filter (fun a => !decide (a ≠ i)) = (List.finRange n).filter (fun a => a == i) := by
      apply List.filter_congr
      intro a _
      by_cases h : a = i <;> simp [h]
    rw [h2, List.filter_beq, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]
    rfl
  rw [h1]
  simp [List.countP_cons]

/-- The function has a positive and a negative copy in `S`, correct on the inputs of weight `k`. -/
def Dual (k : ℕ) (S : Set (Fn n)) (f : Fn n) : Prop :=
  ∃ P ∈ S, ∃ Q ∈ S, ∀ x, count (ins n) x = k → P x = f x ∧ Q x = !f x

theorem Dual.mono {k : ℕ} {S S' : Set (Fn n)} {f : Fn n} (h : Dual k S f) (hS : S ⊆ S') : Dual k S' f := by
  obtain ⟨P, hP, Q, hQ, hx⟩ := h
  exact ⟨P, hS hP, Q, hS hQ, hx⟩

/-- One gate of the circuit: at most two monotone gates. -/
theorem dual_step {k s : ℕ} {S : Set (Fn n)} (h : Avail Bm n s S) (hT : (fun _ => true) ∈ S)
    (hF : (fun _ => false) ∈ S) (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (l : List (Fn n)) (hl : l.length ≤ 2) (hd : ∀ f ∈ l, Dual k S f) :
    ∃ S' : Set (Fn n), S ⊆ S' ∧ Avail Bm n (s + 2) S' ∧ Dual k S' (fun x => op.eval (l.map fun f => f x)) := by
  have triv_true : Dual k S (fun _ : Fin n → Bool => true) := ⟨_, hT, _, hF, fun x _ => ⟨rfl, rfl⟩⟩
  have keep : ∀ f : Fn n, Dual k S f → ∃ S' : Set (Fn n), S ⊆ S' ∧ Avail Bm n (s + 2) S' ∧ Dual k S' f :=
    fun f hf => ⟨S, subset_rfl, h.weaken (by omega) subset_rfl, hf⟩
  rcases hop with rfl | rfl | rfl
  · -- AND
    match l, hl, hd with
    | [], _, _ =>
      have e : (fun x : Fin n → Bool => GateOp.and.eval (([] : List (Fn n)).map fun f => f x)) = fun _ => true := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ triv_true
    | [a], _, hd =>
      have e : (fun x : Fin n → Bool => GateOp.and.eval ([a].map fun f => f x)) = a := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ (hd a (by simp))
    | [a, b], _, hd =>
      obtain ⟨Pa, hPa, Qa, hQa, ha⟩ := hd a (by simp)
      obtain ⟨Pb, hPb, Qb, hQb, hb⟩ := hd b (by simp)
      have h1 := h.and (by simp) hPa hPb
      have h2 := h1.or (by simp) (Set.mem_insert_of_mem _ hQa) (Set.mem_insert_of_mem _ hQb)
      refine ⟨_, fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy), h2,
        _, Set.mem_insert_of_mem _ (Set.mem_insert _ _), _, Set.mem_insert _ _, fun x hx => ?_⟩
      obtain ⟨a1, a2⟩ := ha x hx
      obtain ⟨b1, b2⟩ := hb x hx
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      rw [a1, a2, b1, b2]
      cases a x <;> cases b x <;> simp
    | _ :: _ :: _ :: _, hl, _ => simp at hl
  · -- OR
    match l, hl, hd with
    | [], _, _ =>
      have e : (fun x : Fin n → Bool => GateOp.or.eval (([] : List (Fn n)).map fun f => f x)) = fun _ => false := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ ⟨_, hF, _, hT, fun x _ => ⟨rfl, rfl⟩⟩
    | [a], _, hd =>
      have e : (fun x : Fin n → Bool => GateOp.or.eval ([a].map fun f => f x)) = a := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ (hd a (by simp))
    | [a, b], _, hd =>
      obtain ⟨Pa, hPa, Qa, hQa, ha⟩ := hd a (by simp)
      obtain ⟨Pb, hPb, Qb, hQb, hb⟩ := hd b (by simp)
      have h1 := h.or (by simp) hPa hPb
      have h2 := h1.and (by simp) (Set.mem_insert_of_mem _ hQa) (Set.mem_insert_of_mem _ hQb)
      refine ⟨_, fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy), h2,
        _, Set.mem_insert_of_mem _ (Set.mem_insert _ _), _, Set.mem_insert _ _, fun x hx => ?_⟩
      obtain ⟨a1, a2⟩ := ha x hx
      obtain ⟨b1, b2⟩ := hb x hx
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
      rw [a1, a2, b1, b2]
      cases a x <;> cases b x <;> simp
    | _ :: _ :: _ :: _, hl, _ => simp at hl
  · -- NOT
    match l, hl, hd with
    | [], _, _ =>
      have e : (fun x : Fin n → Bool => GateOp.not.eval (([] : List (Fn n)).map fun f => f x)) = fun _ => true := by
        funext x; simp [GateOp.eval]
      rw [e]; exact keep _ triv_true
    | a :: t, _, hd =>
      obtain ⟨Pa, hPa, Qa, hQa, ha⟩ := hd a (by simp)
      have e : (fun x : Fin n → Bool => GateOp.not.eval ((a :: t).map fun f => f x)) = fun x => !a x := by
        funext x; simp [GateOp.eval]
      rw [e]
      refine keep _ ⟨Qa, hQa, Pa, hPa, fun x hx => ?_⟩
      obtain ⟨a1, a2⟩ := ha x hx
      rw [a1, a2]; simp

/-- The value of a wire as a function of the input. -/
def wf (gs : List Gate) (j : ℕ) : Fn n := fun x => (run gs (List.ofFn x)).getD j false

/-- All gates of the circuit: two monotone gates each. -/
theorem dual_all {k s : ℕ} {S : Set (Fn n)} (h : Avail Bm n s S) (hT : (fun _ => true) ∈ S)
    (hF : (fun _ => false) ∈ S) (h0 : ∀ j, Dual k S (wf ([] : List Gate) j)) (gs : List Gate) :
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    ∃ S' : Set (Fn n), S ⊆ S' ∧ Avail Bm n (s + 2 * gs.length) S' ∧ ∀ j, Dual k S' (wf gs j) := by
  induction gs using List.reverseRecOn with
  | nil => intro _; exact ⟨S, subset_rfl, by simpa using h, h0⟩
  | append_singleton gs g ih =>
    intro hg
    obtain ⟨S1, hS1, h1, hd1⟩ := ih (fun g' hg' => hg g' (by simp [hg']))
    obtain ⟨hop, hlen⟩ := hg g (by simp)
    obtain ⟨S2, hS2, h2, hd2⟩ := dual_step h1 (hS1 hT) (hS1 hF) g.op hop (g.inputs.map fun i => wf gs i)
      (by simpa using hlen) (by
        intro f hf
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hf
        exact hd1 i)
    refine ⟨S2, fun y hy => hS2 (hS1 hy), h2.weaken (by simp; omega) subset_rfl, fun j => ?_⟩
    rcases Nat.lt_trichotomy j (n + gs.length) with hj | hj | hj
    · have e : wf (n := n) (gs ++ [g]) j = wf gs j := by
        funext x
        unfold wf
        rw [run_snoc, List.getD_append _ _ _ _ (by rw [run_length]; simpa using hj)]
      rw [e]; exact (hd1 j).mono hS2
    · have e : wf (n := n) (gs ++ [g]) j =
          fun x => g.op.eval ((g.inputs.map fun i => wf (n := n) gs i).map fun f => f x) := by
        funext x
        unfold wf
        rw [run_snoc, List.getD_append_right _ _ _ _ (by rw [run_length]; simp [hj])]
        simp [run_length, hj, List.map_map, wf, Function.comp_def]
      rw [e]; exact hd2
    · have e : wf (n := n) (gs ++ [g]) j = fun _ => false := by
        funext x
        unfold wf
        rw [List.getD_eq_default]
        rw [run_length]; simp; omega
      rw [e]
      exact ⟨_, hS2 (hS1 hF), _, hS2 (hS1 hT), fun x _ => ⟨rfl, rfl⟩⟩

end slice



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section main

variable {n : ℕ}

/-- The number of true inputs. -/
def wt (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

theorem neg_thr (k : ℕ) (i : Fin n) (x : Fin n → Bool) (hx : count (ins n) x = k) :
    decide (k ≤ count (oth i) x) = !x i := by
  have := count_oth i x
  cases hxi : x i <;> simp [hxi] at this ⊢ <;> omega

/-- The inputs, the constants, and for every input the threshold that replaces its negation. -/
theorem base_avail (k : ℕ) : ∀ m ≤ n, ∃ S : Set (Fn n), Avail Bm n (2 + m * (2 + n * (2 * k))) S ∧
    (∀ i : Fin n, (fun x : Fin n → Bool => x i) ∈ S) ∧ (fun _ => true) ∈ S ∧ (fun _ => false) ∈ S ∧
    ∀ i : Fin n, i.val < m → (fun x => decide (k ≤ count (oth i) x)) ∈ S := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨_, (((Avail.inputs Bm n).true (by simp)).false (by simp)).weaken (by omega) subset_rfl, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
    · intro i hi
      exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm
    obtain ⟨S1, h1, hin, hT, hF, hN⟩ := ih (by omega)
    have h2 := h1.thr (by simp) (by simp) (oth ⟨m, by omega⟩) (by
      intro f hf
      unfold oth at hf
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
      exact hin t) k
    have hlen : (oth (⟨m, by omega⟩ : Fin n)).length ≤ n := by
      unfold oth
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) (by simp)
    refine ⟨_, h2.weaken ?_ subset_rfl, fun i => Or.inl (hin i), Or.inl hT, Or.inl hF, ?_⟩
    · have := Nat.mul_le_mul_right (2 * k) hlen
      nlinarith
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact Or.inl (hN i h)
      · have : i = ⟨m, by omega⟩ := Fin.ext h
        rw [this]
        exact Or.inr ⟨k, le_rfl, rfl⟩

/-- **Slices.** A circuit with NOT gates becomes, for every `k`, a monotone circuit of at most twice the
size plus `14 n ^ 3` gates that agrees with it on weight `k`, is false below and true above. -/
theorem slice_mono (n k : ℕ) (C : Circuit) (hC : FanInTwo C) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ 2 * C.size + 14 * n ^ 3 ∧ ∀ x : Fin n → Bool,
      M.eval (List.ofFn x) = if wt x < k then false else if k < wt x then true else C.eval (List.ofFn x) := by
  have hwt : ∀ x : Fin n → Bool, wt x ≤ n := fun x => by
    unfold wt
    exact le_trans (Finset.card_le_univ _) (by simp)
  by_cases hkn : n < k
  · refine ⟨⟨[], n⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x => ?_⟩
    rw [if_pos (lt_of_le_of_lt (hwt x) hkn)]
    simp [Circuit.eval, Circuit.wires]
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := by omega
    subst hk0
    have hx : ∀ x : Fin 0 → Bool, wt x = 0 := fun x => by have := hwt x; omega
    by_cases hv : C.eval [] = true
    · have hsz : 1 ≤ C.size := by
        by_contra h
        have : C.gates = [] := List.length_eq_zero_iff.1 (by unfold Circuit.size at h; omega)
        simp [Circuit.eval, Circuit.wires, this] at hv
      refine ⟨⟨[⟨GateOp.and, []⟩], 0⟩, fun g hg => by simp at hg; subst hg; simp, ?_, fun x => ?_⟩
      · show 1 ≤ 2 * C.size + 14 * 0 ^ 3
        omega
      · have hxe : List.ofFn x = [] := by simp
        rw [hx x, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), hxe, hv]
        rfl
    · refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, by simp [Circuit.size], fun x => ?_⟩
      have hxe : List.ofFn x = [] := by simp
      have hv' : C.eval [] = false := by simpa using hv
      rw [hx x, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), hxe, hv']
      rfl
  · have hn1 : 1 ≤ n := by omega
    have hk : k ≤ n := by omega
    obtain ⟨S0, h0, hin, hT, hF, hN⟩ := base_avail (n := n) k n le_rfl
    have h1 := h0.thr (by simp) (by simp) (ins n) (by
      intro f hf
      unfold ins at hf
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
      exact hin t) (k + 1)
    have hd0 : ∀ j, Dual k (S0 ∪ {f | ∃ j ≤ k + 1, f = fun x => decide (j ≤ count (ins n) x)})
        (wf ([] : List Gate) j) := by
      intro j
      by_cases hj : j < n
      · have e : wf (n := n) ([] : List Gate) j = fun x => x ⟨j, hj⟩ := by
          funext x
          simp [wf, run, List.getD_eq_getElem?_getD, hj]
        rw [e]
        exact ⟨_, Or.inl (hin _), _, Or.inl (hN ⟨j, hj⟩ hj), fun x hx => ⟨rfl, neg_thr k _ x hx⟩⟩
      · have e : wf (n := n) ([] : List Gate) j = fun _ => false := by
          funext x
          simp [wf, run, List.getD_eq_getElem?_getD, hj]
        rw [e]
        exact ⟨_, Or.inl hF, _, Or.inl hT, fun x _ => ⟨rfl, rfl⟩⟩
    obtain ⟨S2, hS2, h2, hd2⟩ := dual_all h1 (Or.inl hT) (Or.inl hF) hd0 C.gates hC
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hd2 C.output
    have hTk : (fun x : Fin n → Bool => decide (k ≤ count (ins n) x)) ∈ S2 :=
      hS2 (Or.inr ⟨k, by omega, rfl⟩)
-- github.com/jkivilin/pequalnp-related-findings · three-colouring-circuits/lean/ThreeColouring.lean · wm__gh_jkivilin_03198308_26
    have hTk1 : (fun x : Fin n → Bool => decide (k + 1 ≤ count (ins n) x)) ∈ S2 :=
      hS2 (Or.inr ⟨k + 1, le_rfl, rfl⟩)
    have g1 := h2.or (by simp) hP hTk1
    have g2 := g1.and (by simp) (Set.mem_insert_of_mem _ hTk) (Set.mem_insert _ _)
    obtain ⟨M, hM1, hM2, hM3⟩ := g2.monotone2 (Set.mem_insert _ _)
    refine ⟨M, hM1, le_trans hM2 ?_, fun x => ?_⟩
    · have hl : (ins n).length = n := by simp [ins]
      rw [hl]
      show 2 + n * (2 + n * (2 * k)) + 2 + n * (2 * (k + 1)) + 2 * C.gates.length + 1 + 1 ≤
        2 * C.gates.length + 14 * n ^ 3
      have h3 : n * (n * k) ≤ n ^ 3 := by
        calc n * (n * k) ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
          _ = n ^ 3 := by ring
      have h4 : n * k ≤ n ^ 3 := by
        calc n * k ≤ n * (n * n) := Nat.mul_le_mul_left _ (le_trans hk (Nat.le_mul_of_pos_left _ hn1))
          _ = n ^ 3 := by ring
      have h5 : n ≤ n ^ 3 := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_pos hn1 hn1)
          _ = n ^ 3 := by ring
      nlinarith
    · rw [hM3]
      have hc : count (ins n) x = wt x := count_ins x
      rw [hc]
      by_cases h1' : wt x < k
      · rw [if_pos h1']
        simp [h1']
      · rw [if_neg h1']
        by_cases h2' : k < wt x
        · rw [if_pos h2']
          have : k ≤ wt x := by omega
          simp [this, h2']
        · rw [if_neg h2']
          have hw : wt x = k := by omega
          have := (hPQ x (by rw [hc, hw])).1
          rw [this, hw]
          simp
          rfl

/-- A `k`-slice function with a circuit of size `s` has a monotone circuit of size `2 s + 14 n ^ 3`. -/
theorem slice_circuit (n k s : ℕ) (f : (Fin n → Bool) → Bool) (hlo : ∀ x, wt x < k → f x = false)
    (hhi : ∀ x, k < wt x → f x = true) (h : HasCircuitSize n f s) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ 2 * s + 14 * n ^ 3 ∧ ∀ x : Fin n → Bool, M.eval (List.ofFn x) = f x := by
  obtain ⟨C, hC, hs, hf⟩ := h
  obtain ⟨M, h1, h2, h3⟩ := slice_mono n k C hC
  refine ⟨M, h1, by omega, fun x => ?_⟩
  rw [h3]
  by_cases h1' : wt x < k
  · rw [if_pos h1', hlo x h1']
  · rw [if_neg h1']
    by_cases h2' : k < wt x
    · rw [if_pos h2', hhi x h2']
    · rw [if_neg h2', hf]

/-- The bridge: a monotone lower bound for a slice function is a lower bound for circuits with NOT gates. -/
theorem slice_lower (n k s : ℕ) (f : (Fin n → Bool) → Bool) (hlo : ∀ x, wt x < k → f x = false)
    (hhi : ∀ x, k < wt x → f x = true)
    (hmono : ∀ M : Circuit, Monotone2 M → (∀ x : Fin n → Bool, M.eval (List.ofFn x) = f x) →
      2 * s + 14 * n ^ 3 < M.size) : ¬ HasCircuitSize n f s := by
  intro h
  obtain ⟨M, h1, h2, h3⟩ := slice_circuit n k s f hlo hhi h
  have := hmono M h1 h3
  omega

end main


end SliceFn

/-! ## Every slice of list three-colouring is easy without NOT -/

/-- For a fixed graph of degree at most `D`, every slice of the list-colouring function (its values on
the lists with exactly `w` allowed pairs, `false` below and `true` above) has a circuit of AND and OR
gates only, of at most `2 C 2^(n/k) + 14 (3n)^3` gates. So a strongly exponential lower bound for
monotone circuits computing list colouring cannot come from a single slice. -/
theorem slice_colouring (D k : ℕ) (hk : 1 ≤ k) : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ D) → ∀ w : ℕ, ∃ M : PEqualNP.CircuitLowerBounds.Circuit, SliceFn.Monotone2 M ∧
      M.size ≤ 2 * (C * 2 ^ (n / k)) + 14 * (n * 3) ^ 3 ∧
      ∀ L : Fin (n * 3) → Bool, M.eval (List.ofFn L) =
        if SliceFn.wt L < w then false else if w < SliceFn.wt L then true else SubexpColouring.colFn G L := by
  obtain ⟨C, hC⟩ := SubexpColouring.T1 D k hk
  refine ⟨C, fun n G _ hD w => ?_⟩
  obtain ⟨Cc, hfan, hsize, heval⟩ := hC n G hD
  obtain ⟨M, hM, hMs, hMe⟩ := SliceFn.slice_mono (n * 3) w Cc hfan
  refine ⟨M, hM, le_trans hMs (by omega), fun L => ?_⟩
  rw [hMe L, heval L]

#print axioms slice_colouring
#print axioms SubexpColouring.T0a
#print axioms SubexpColouring.T1
#print axioms SubexpColouring.T4

-- End of three-colouring-circuits/lean/ThreeColouring.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_03198308
