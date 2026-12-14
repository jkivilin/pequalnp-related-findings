import Mathlib

/-
  nechiporuk/lean/Nechiporuk.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5f5a555a.
-/

/-!
The formula definitions that follow are those of the pequalnp.com project
(github.com/open-goat/pequalnp-proofs, PEqualNP/Defs/DeMorganFormula.lean, Apache 2.0).
-/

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
# Nechiporuk's lower bound for de Morgan formulas

For a block `S` of variables, a formula with `l ≥ 1` leaves in `S` has at most `16^l / 4`
subfunctions on `S` (`block_bound`). Summed over disjoint blocks: `Σ (⌈log₂ c_i⌉ + 2) ≤ 4 L`
(`nechiporuk`). Element distinctness on `m` numbers of `2t` bits, `m ≤ 2^t`, needs at least
`m (t (m-1) + 2) / 4` leaves (`ed_lower`).
-/

namespace SP56

open PEqualNP.MetaComplexity Finset

theorem ifp {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

variable {n : ℕ}

/-- The input that agrees with `y` on `S` and with `ρ` elsewhere. -/
def mix (S : Finset (Fin n)) (ρ y : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then y i else ρ i

/-- The subfunctions of `f` on the block `S`: fix the variables outside `S` in all ways. -/
def subs (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Finset ((Fin n → Bool) → Bool) :=
  univ.image (fun ρ => fun y => f (mix S ρ y))

/-- The number of leaves of a formula that carry a variable of `S`. -/
def leavesIn (S : Finset (Fin n)) : DMFormula n → ℕ
  | DMFormula.lit i _ => if i ∈ S then 1 else 0
  | DMFormula.and φ ψ => leavesIn S φ + leavesIn S ψ
  | DMFormula.or φ ψ => leavesIn S φ + leavesIn S ψ

/-- `f` does not depend on the variables in `S`. -/
def SFree (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x x' : Fin n → Bool, (∀ i, i ∉ S → x i = x' i) → f x = f x'

def neg (g : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool := fun y => !g y

def cF : (Fin n → Bool) → Bool := fun _ => false

def cT : (Fin n → Bool) → Bool := fun _ => true

/-- A set of functions with its negations and the two constants. -/
def cl (T : Finset ((Fin n → Bool) → Bool)) : Finset ((Fin n → Bool) → Bool) :=
  T ∪ T.image neg ∪ {cF, cT}

theorem mem_cl (T : Finset ((Fin n → Bool) → Bool)) (g : (Fin n → Bool) → Bool) :
    g ∈ cl T ↔ g ∈ T ∨ (∃ t ∈ T, neg t = g) ∨ g = cF ∨ g = cT := by
  simp only [cl, mem_union, mem_image, mem_insert, mem_singleton, or_assoc]

theorem subset_cl (T : Finset ((Fin n → Bool) → Bool)) : T ⊆ cl T := by
  intro g hg
  rw [mem_cl]
  exact Or.inl hg

theorem cl_mono {T U : Finset ((Fin n → Bool) → Bool)} (h : T ⊆ U) : cl T ⊆ cl U := by
  intro g
  rw [mem_cl, mem_cl]
  rintro (h1 | ⟨t, ht, rfl⟩ | h1 | h1)
  · exact Or.inl (h h1)
  · exact Or.inr (Or.inl ⟨t, h ht, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

theorem neg_neg' (g : (Fin n → Bool) → Bool) : neg (neg g) = g := by
  funext y
  simp [neg]

theorem cl_cl (T : Finset ((Fin n → Bool) → Bool)) : cl (cl T) ⊆ cl T := by
  intro g
  rw [mem_cl]
  rintro (h1 | ⟨t, ht, rfl⟩ | h1 | h1)
  · exact h1
  · rw [mem_cl] at ht ⊢
    rcases ht with h2 | ⟨u, hu, rfl⟩ | h2 | h2
    · exact Or.inr (Or.inl ⟨t, h2, rfl⟩)
    · rw [neg_neg']; exact Or.inl hu
    · rw [h2]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h2]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [mem_cl]; exact Or.inr (Or.inr (Or.inl h1))
  · rw [mem_cl]; exact Or.inr (Or.inr (Or.inr h1))

theorem card_cl_le (T : Finset ((Fin n → Bool) → Bool)) : (cl T).card ≤ 2 * T.card + 2 := by
  unfold cl
  have h1 := card_union_le (T ∪ T.image neg) {cF, cT}
  have h2 := card_union_le T (T.image neg)
  have h3 : (T.image neg).card ≤ T.card := card_image_le
  have h4 : ({cF, cT} : Finset ((Fin n → Bool) → Bool)).card ≤ 2 := Finset.card_le_two
  omega

theorem mix_off (S : Finset (Fin n)) (ρ y y' : Fin n → Bool) :
    ∀ i, i ∉ S → mix S ρ y i = mix S ρ y' i := by
  intro i hi
  simp [mix, hi]

/-- Two parts that both meet the block: the subfunctions are pairs of subfunctions. -/
theorem subs_op_both (S : Finset (Fin n)) (f g : (Fin n → Bool) → Bool)
    (op : Bool → Bool → Bool) :
    subs S (fun x => op (f x) (g x)) ⊆
      image₂ (fun a b => fun y => op (a y) (b y)) (subs S f) (subs S g) := by
  intro h hh
  obtain ⟨ρ, -, rfl⟩ := mem_image.mp hh
  exact mem_image₂.mpr ⟨_, mem_image.mpr ⟨ρ, mem_univ _, rfl⟩, _,
    mem_image.mpr ⟨ρ, mem_univ _, rfl⟩, rfl⟩

/-- One part misses the block: it is a constant, and the gate passes the other part through
or is constant. -/
theorem subs_op_free (S : Finset (Fin n)) (f g : (Fin n → Bool) → Bool)
    (op : Bool → Bool → Bool)
    (hr : ∀ c, (∀ a, op a c = a) ∨ (∀ a, op a c = false) ∨ (∀ a, op a c = true))
    (hg : SFree S g) : subs S (fun x => op (f x) (g x)) ⊆ cl (subs S f) := by
  intro h hh
  obtain ⟨ρ, -, rfl⟩ := mem_image.mp hh
  have hc : ∀ y, g (mix S ρ y) = g (mix S ρ ρ) := fun y => hg _ _ (mix_off S ρ y ρ)
  rw [mem_cl]
  rcases hr (g (mix S ρ ρ)) with h1 | h1 | h1
  · left
    refine mem_image.mpr ⟨ρ, mem_univ _, ?_⟩
    funext y
    show f (mix S ρ y) = op (f (mix S ρ y)) (g (mix S ρ y))
    rw [hc y, h1]
  · right; right; left
    funext y
    show op _ _ = false
    rw [hc y, h1]
  · right; right; right
    funext y
    show op _ _ = true
    rw [hc y, h1]

/-- The induction step for a gate. -/
theorem step (S : Finset (Fin n)) (f g : (Fin n → Bool) → Bool) (op : Bool → Bool → Bool)
    (hr : ∀ c, (∀ a, op a c = a) ∨ (∀ a, op a c = false) ∨ (∀ a, op a c = true))
    (hl : ∀ c, (∀ a, op c a = a) ∨ (∀ a, op c a = false) ∨ (∀ a, op c a = true))
    (lf lg : ℕ) (hf0 : lf = 0 → SFree S f)
    (hf1 : 1 ≤ lf → 4 * (cl (subs S f)).card ≤ 16 ^ lf)
    (hg0 : lg = 0 → SFree S g)
    (hg1 : 1 ≤ lg → 4 * (cl (subs S g)).card ≤ 16 ^ lg) :
    (lf + lg = 0 → SFree S (fun x => op (f x) (g x))) ∧
      (1 ≤ lf + lg → 4 * (cl (subs S (fun x => op (f x) (g x)))).card ≤ 16 ^ (lf + lg)) := by
  refine ⟨fun h0 => ?_, fun _ => ?_⟩
  · have a := hf0 (by omega)
    have b := hg0 (by omega)
    intro x x' hx
    show op (f x) (g x) = op (f x') (g x')
    rw [a x x' hx, b x x' hx]
  · rcases Nat.eq_zero_or_pos lf with hlf | hlf
    · have hsub := subs_op_free S g f (fun a b => op b a) hl (hf0 hlf)
      have h2 : cl (subs S (fun x => op (f x) (g x))) ⊆ cl (subs S g) :=
        (cl_mono hsub).trans (cl_cl _)
      have h3 := card_le_card h2
      have h4 := hg1 (by omega)
      rw [hlf, zero_add]
      omega
    · rcases Nat.eq_zero_or_pos lg with hlg | hlg
      · have hsub := subs_op_free S f g op hr (hg0 hlg)
        have h2 : cl (subs S (fun x => op (f x) (g x))) ⊆ cl (subs S f) :=
          (cl_mono hsub).trans (cl_cl _)
        have h3 := card_le_card h2
        have h4 := hf1 hlf
        rw [hlg, add_zero]
        omega
      · have h2 := card_le_card (subs_op_both S f g op)
        have h3 := card_image₂_le (fun a b => fun y => op (a y) (b y)) (subs S f) (subs S g)
        have h4 := card_cl_le (subs S (fun x => op (f x) (g x)))
        have a1 := card_le_card (subset_cl (subs S f))
        have a2 := card_le_card (subset_cl (subs S g))
        have b1 := hf1 hlf
        have b2 := hg1 hlg
        have q1 : 16 ^ 1 ≤ 16 ^ lf := Nat.pow_le_pow_right (by norm_num) hlf
        have q2 : 16 ^ 1 ≤ 16 ^ lg := Nat.pow_le_pow_right (by norm_num) hlg
        rw [pow_add]
        have h16 : (4 * (subs S f).card) * (4 * (subs S g).card) ≤ 16 ^ lf * 16 ^ lg :=
          Nat.mul_le_mul (by omega) (by omega)
        have hXY : 16 ^ 1 * 16 ^ 1 ≤ 16 ^ lf * 16 ^ lg := Nat.mul_le_mul q1 q2
        have e : (4 * (subs S f).card) * (4 * (subs S g).card)
            = 16 * ((subs S f).card * (subs S g).card) := by ring
        rw [e] at h16
        generalize (subs S f).card * (subs S g).card = AB at h3 h16
        generalize 16 ^ lf * 16 ^ lg = XY at h16 hXY ⊢
        omega

theorem formula_inv (S : Finset (Fin n)) (φ : DMFormula n) :
    (leavesIn S φ = 0 → SFree S φ.eval) ∧
      (1 ≤ leavesIn S φ → 4 * (cl (subs S φ.eval)).card ≤ 16 ^ leavesIn S φ) := by
  induction φ with
  | lit i b =>
    by_cases hi : i ∈ S
    · simp only [leavesIn, ifp hi]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have hs : subs S (DMFormula.lit i b).eval ⊆ {(DMFormula.lit i b).eval} := by
        intro h hh
        obtain ⟨ρ, -, rfl⟩ := mem_image.mp hh
        rw [mem_singleton]
        funext y
        simp [DMFormula.eval, mix, hi]
      have h1 := card_le_card hs
      have h2 := card_cl_le (subs S (DMFormula.lit i b).eval)
      rw [card_singleton] at h1
      omega
    · simp only [leavesIn, ifn hi]
      refine ⟨fun _ x x' hx => ?_, fun h => by omega⟩
      simp [DMFormula.eval, hx i hi]
  | and φ ψ ih1 ih2 =>
    have e : (DMFormula.and φ ψ).eval = fun x => φ.eval x && ψ.eval x := funext fun x => rfl
    rw [e]
    exact step S φ.eval ψ.eval (fun a b => a && b) (by intro c; cases c <;> simp)
      (by intro c; cases c <;> simp) _ _ ih1.1 ih1.2 ih2.1 ih2.2
  | or φ ψ ih1 ih2 =>
    have e : (DMFormula.or φ ψ).eval = fun x => φ.eval x || ψ.eval x := funext fun x => rfl
    rw [e]
    exact step S φ.eval ψ.eval (fun a b => a || b) (by intro c; cases c <;> simp)
-- github.com/jkivilin/pequalnp-related-findings · nechiporuk/lean/Nechiporuk.lean · wm__gh_jkivilin_5f5a555a_1
      (by intro c; cases c <;> simp) _ _ ih1.1 ih1.2 ih2.1 ih2.2

/-- The counting lemma: with no leaf in `S` there are at most 2 subfunctions on `S`; with
`l ≥ 1` leaves in `S` at most `16^l / 4`. -/
theorem block_bound (S : Finset (Fin n)) (φ : DMFormula n) :
    (leavesIn S φ = 0 → (subs S φ.eval).card ≤ 2) ∧
      (1 ≤ leavesIn S φ → 4 * (subs S φ.eval).card ≤ 16 ^ leavesIn S φ) := by
  obtain ⟨h0, h1⟩ := formula_inv S φ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hf := h0 h
    have hs : subs S φ.eval ⊆ {cF, cT} := by
      intro g hg
      obtain ⟨ρ, -, rfl⟩ := mem_image.mp hg
      have hc : ∀ y, φ.eval (mix S ρ y) = φ.eval (mix S ρ ρ) :=
        fun y => hf _ _ (mix_off S ρ y ρ)
      rw [mem_insert, mem_singleton]
      cases hv : φ.eval (mix S ρ ρ) with
      | false => left; funext y; show φ.eval (mix S ρ y) = false; rw [hc y, hv]
      | true => right; funext y; show φ.eval (mix S ρ y) = true; rw [hc y, hv]
    exact (card_le_card hs).trans Finset.card_le_two
  · have := card_le_card (subset_cl (subs S φ.eval))
    have := h1 h
    omega

/-- Disjoint blocks share no leaf. -/
theorem sum_leavesIn {ι : Type*} (I : Finset ι) (S : ι → Finset (Fin n))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)) (φ : DMFormula n) :
    ∑ i ∈ I, leavesIn (S i) φ ≤ φ.leaves := by
  induction φ with
  | lit v b =>
    simp only [leavesIn, DMFormula.leaves]
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro a ha b' hb
    by_contra hab
    have := hd a (mem_of_mem_filter _ ha) b' (mem_of_mem_filter _ hb) hab
    exact Finset.disjoint_left.mp this (mem_filter.mp ha).2 (mem_filter.mp hb).2
  | and φ ψ ih1 ih2 =>
    simp only [leavesIn, DMFormula.leaves, sum_add_distrib]
    omega
  | or φ ψ ih1 ih2 =>
    simp only [leavesIn, DMFormula.leaves, sum_add_distrib]
    omega

/-- Nechiporuk's bound: for disjoint blocks with `c_i ≥ 3` subfunctions each,
`Σ (⌈log₂ c_i⌉ + 2) ≤ 4 L(f)`. -/
theorem nechiporuk {ι : Type*} (I : Finset ι) (S : ι → Finset (Fin n))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)) (f : (Fin n → Bool) → Bool)
    (hc : ∀ i ∈ I, 3 ≤ (subs (S i) f).card) (s : ℕ) (h : HasLeafSize n f s) :
    ∑ i ∈ I, (Nat.clog 2 (subs (S i) f).card + 2) ≤ 4 * s := by
  obtain ⟨φ, hφ, he⟩ := h
  have hf : φ.eval = f := funext he
  subst hf
  have key : ∀ i ∈ I, Nat.clog 2 (subs (S i) φ.eval).card + 2 ≤ 4 * leavesIn (S i) φ := by
    intro i hi
    obtain ⟨b0, b1⟩ := block_bound (S i) φ
    have h3 := hc i hi
    have hl : 1 ≤ leavesIn (S i) φ := by
      by_contra hneg
      have := b0 (by omega)
      omega
    have h4 := b1 hl
    obtain ⟨l, hl'⟩ : ∃ l, leavesIn (S i) φ = l + 1 := ⟨leavesIn (S i) φ - 1, by omega⟩
    rw [hl'] at h4 ⊢
    have h5 : (subs (S i) φ.eval).card ≤ 2 ^ (4 * l + 2) := by
      have e : (16 : ℕ) ^ (l + 1) = 4 * 2 ^ (4 * l + 2) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul,
          show 4 * (l + 1) = (4 * l + 2) + 2 by ring, pow_add]
        ring
      omega
    have := Nat.clog_le_of_le_pow h5
    omega
  calc ∑ i ∈ I, (Nat.clog 2 (subs (S i) φ.eval).card + 2)
      ≤ ∑ i ∈ I, 4 * leavesIn (S i) φ := Finset.sum_le_sum key
    _ = 4 * ∑ i ∈ I, leavesIn (S i) φ := by rw [Finset.mul_sum]
    _ ≤ 4 * φ.leaves := Nat.mul_le_mul_left _ (sum_leavesIn I S hd φ)
    _ ≤ 4 * s := Nat.mul_le_mul_left _ hφ

/-! ## Element distinctness -/

variable {m t : ℕ}

/-- The `i`-th number of the input: `2t` bits, laid out by `e`. -/
def row (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) (x : Fin n → Bool) (i : Fin m) :
    Fin t ⊕ Fin t → Bool := fun w => x (e.symm (i, w))

/-- Element distinctness: the `m` numbers are pairwise different. -/
def ED (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) : (Fin n → Bool) → Bool :=
  fun x => decide (Function.Injective (row e x))

/-- The variables of the `i`-th number. -/
def block (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) (i : Fin m) : Finset (Fin n) :=
  univ.filter (fun v => (e v).1 = i)

private theorem wm__gh_jkivilin_5f5a555a_1 : True := trivial

theorem row_mix (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) (i : Fin m) (ρ y : Fin n → Bool)
    (j : Fin m) :
    row e (mix (block e i) ρ y) j = if j = i then row e y j else row e ρ j := by
  funext w
  by_cases h : j = i <;> simp [row, mix, block, h]

/-- The input whose `k`-th number has first half `code k` and second half `s k`. -/
def asg (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) (code s : Fin m → Fin t → Bool) : Fin n → Bool :=
  fun v => Sum.elim (code (e v).1) (s (e v).1) (e v).2

theorem row_asg (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) (code s : Fin m → Fin t → Bool)
    (k : Fin m) : row e (asg e code s) k = Sum.elim (code k) (s k) := by
  funext w
  simp [row, asg]

def ext (i : Fin m) (d : {k : Fin m // k ≠ i} → Fin t → Bool) : Fin m → Fin t → Bool :=
  fun k => if h : k = i then fun _ => false else d ⟨k, h⟩

theorem ext_ne (i : Fin m) (d : {k : Fin m // k ≠ i} → Fin t → Bool) (k : Fin m) (hk : k ≠ i) :
    ext i d k = d ⟨k, hk⟩ := by
  simp [ext, hk]

/-- Each block of element distinctness has at least `(2^t)^(m-1)` subfunctions: give the other
numbers distinct first halves and arbitrary second halves. -/
theorem ed_subs (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) (code : Fin m → Fin t → Bool)
    (hcode : Function.Injective code) (i : Fin m) :
    (2 ^ t) ^ (m - 1) ≤ (subs (block e i) (ED e)).card := by
  classical
  have hcard : Fintype.card ({k : Fin m // k ≠ i} → Fin t → Bool) = (2 ^ t) ^ (m - 1) := by
    simp [Fintype.card_subtype_compl]
  rw [← hcard, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn
    (fun d => fun y => ED e (mix (block e i) (asg e code (ext i d)) y))
  · intro d _
    exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
  · intro d _ d' _ hdd
    funext ⟨k, hk⟩
    by_contra hne
    let y : Fin n → Bool := fun v => Sum.elim (code k) (d ⟨k, hk⟩) (e v).2
    have hy : row e y i = Sum.elim (code k) (d ⟨k, hk⟩) := by
      funext w
      simp [row, y]
    have h1 := congrFun hdd y
    simp only at h1
    have hL : ED e (mix (block e i) (asg e code (ext i d)) y) = false := by
      simp only [ED, decide_eq_false_iff_not]
      intro hinj
      have : row e (mix (block e i) (asg e code (ext i d)) y) i
          = row e (mix (block e i) (asg e code (ext i d)) y) k := by
        rw [row_mix, row_mix, ifp rfl, ifn hk, hy, row_asg, ext_ne i d k hk]
      exact hk (hinj this).symm
    have key : ∀ b, b ≠ i →
        Sum.elim (code k) (d ⟨k, hk⟩) = Sum.elim (code b) (ext i d' b) → False := by
      intro b hb hab
      have c1 : code k = code b := by
        funext u
        exact congrFun hab (Sum.inl u)
      have hkb : k = b := hcode c1
      subst hkb
      have c2 : d ⟨k, hk⟩ = ext i d' k := by
        funext u
        exact congrFun hab (Sum.inr u)
      rw [ext_ne i d' k hk] at c2
      exact hne c2
    have hR : ED e (mix (block e i) (asg e code (ext i d')) y) = true := by
      simp only [ED, decide_eq_true_eq]
      intro a b hab
      rw [row_mix, row_mix] at hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · exfalso
        subst ha
        rw [ifp rfl, ifn hb, hy, row_asg] at hab
        exact key b hb hab
      · exfalso
        subst hb
        rw [ifn ha, ifp rfl, hy, row_asg] at hab
        exact key a ha hab.symm
      · rw [ifn ha, ifn hb, row_asg, row_asg] at hab
        have c1 : code a = code b := by
          funext u
          exact congrFun hab (Sum.inl u)
        exact hcode c1
    rw [hL, hR] at h1
    exact absurd h1 (by decide)

/-- Element distinctness on `m ≤ 2^t` numbers of `2t` bits: a formula has at least
`m (t (m-1) + 2) / 4` leaves. -/
theorem ed_formula (e : Fin n ≃ Fin m × (Fin t ⊕ Fin t)) (hm : m ≤ 2 ^ t)
    (h2 : 2 ≤ t * (m - 1)) (s : ℕ) (h : HasLeafSize n (ED e) s) :
    m * (t * (m - 1) + 2) ≤ 4 * s := by
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin t → Bool)
    (by simpa using hm)
  have hc : ∀ i, 2 ^ (t * (m - 1)) ≤ (subs (block e i) (ED e)).card := fun i => by
    have := ed_subs e code code.injective i
    rwa [← pow_mul] at this
  have h3 : ∀ i ∈ (univ : Finset (Fin m)), 3 ≤ (subs (block e i) (ED e)).card := by
    intro i _
    have h4 : 2 ^ 2 ≤ 2 ^ (t * (m - 1)) := Nat.pow_le_pow_right (by norm_num) h2
    have := hc i
    omega
  have hdis : ∀ i ∈ (univ : Finset (Fin m)), ∀ j ∈ (univ : Finset (Fin m)), i ≠ j →
      Disjoint (block e i) (block e j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [block, mem_filter, mem_univ, true_and] at hv hv'
    exact hij (hv.symm.trans hv')
  have hN := nechiporuk univ (block e) hdis (ED e) h3 s h
  have h4 : ∀ i, t * (m - 1) ≤ Nat.clog 2 (subs (block e i) (ED e)).card := by
    intro i
    calc t * (m - 1) = Nat.clog 2 (2 ^ (t * (m - 1))) := (Nat.clog_pow 2 _ (by norm_num)).symm
      _ ≤ _ := Nat.clog_mono_right 2 (hc i)
  calc m * (t * (m - 1) + 2) = ∑ _i : Fin m, (t * (m - 1) + 2) := by simp
    _ ≤ ∑ i : Fin m, (Nat.clog 2 (subs (block e i) (ED e)).card + 2) :=
        Finset.sum_le_sum (fun i _ => by have := h4 i; omega)
    _ ≤ 4 * s := hN

/-- The layout on `Fin (m (t + t))`: variable `i (t + t) + j` is bit `j` of number `i`. -/
def layout (m t : ℕ) : Fin (m * (t + t)) ≃ Fin m × (Fin t ⊕ Fin t) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)

/-- Element distinctness on `Fin n`, `n = 2 t m`: at least `m (t (m-1) + 2) / 4` leaves. With
`t = ⌈log₂ m⌉` this is about `n² / (16 log₂ n)`. -/
theorem ed_lower (m t : ℕ) (hm : m ≤ 2 ^ t) (h2 : 2 ≤ t * (m - 1)) (s : ℕ)
    (h : HasLeafSize (m * (t + t)) (ED (layout m t)) s) : m * (t * (m - 1) + 2) ≤ 4 * s :=
  ed_formula (layout m t) hm h2 s h

end SP56

#print axioms SP56.block_bound
#print axioms SP56.nechiporuk
#print axioms SP56.ed_subs
#print axioms SP56.ed_lower

#print axioms SP56.nechiporuk
#print axioms SP56.ed_lower

-- End of nechiporuk/lean/Nechiporuk.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5f5a555a
