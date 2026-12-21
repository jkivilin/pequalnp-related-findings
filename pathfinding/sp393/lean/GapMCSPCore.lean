import Mathlib

/-
  pathfinding/sp393/lean/GapMCSPCore.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_609e822c.
-/

/-!
# Combinatorial core of the program-length lower bound for gap-MCSP (side project 392)

The proof in `side-project392_workdir/PROOF.md` follows Barrington and Straubing, "Superlinear
lower bounds for bounded-width branching programs" (JCSS 1995). This file formalizes its
combinatorial ingredients:

* `pow_add_mul_eq`, `prod_map_wordU_eq`, `value_wordU_eq`: the two words `1^(t+mq) 0^t` and
  `1^t 0^(t+mq)` have the same image under every homomorphism into a monoid with
  `x^(t+q) = x^t`, and the same value under several sweeps (PROOF.md, Step 4).
* `PChain`, `card_le_of_no_chain`, `exists_chain`, `PChain.exists_fun`: the chain lemma of
  Erdős–Szekeres type (Barrington–Straubing Lemma 3.1; PROOF.md, Step 3).
* `segment_product`, `segment_product_reverse`: on a chain whose consecutive pairs have one
  colour, the product of segment values is a product of per-letter elements (PROOF.md, Step 3).
* `exists_avoiding`, `fibre_le_of_factor`, `card_image_circuits`: the counting step in an abstract
  finite form (PROOF.md, Step 5).

Not formalized: programs and their restrictions (Step 1), the Cai–Lipton sweeping lemma (Step 2),
truth tables and circuit complexity, and the asymptotic parameter inequalities (Step 6).
-/

namespace SP393

open Finset

/-! ### Step 4: the two words -/

section Identity

variable {M : Type*} [Monoid M]

/-- From `x^(t+q) = x^t` for all `x`, also `x^(t+m*q) = x^t`. -/
theorem pow_add_mul_eq {t q : ℕ} (h : ∀ x : M, x ^ (t + q) = x ^ t) (x : M) (m : ℕ) :
    x ^ (t + m * q) = x ^ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t + (m + 1) * q = m * q + (t + q) := by ring
    rw [e, pow_add, h, ← pow_add, add_comm]
    exact ih

/-- The word `1^(t+mq) 0^t`. -/
def wordU (t m q : ℕ) : List Bool := List.replicate (t + m * q) true ++ List.replicate t false

/-- The word `1^t 0^(t+mq)`. -/
def wordV (t m q : ℕ) : List Bool := List.replicate t true ++ List.replicate (t + m * q) false

theorem length_wordU (t m q : ℕ) : (wordU t m q).length = 2 * t + m * q := by
  simp [wordU]; ring

theorem length_wordV (t m q : ℕ) : (wordV t m q).length = 2 * t + m * q := by
  simp [wordV]; ring

/-- Number of letters `1`: `t + m*q` in `wordU`, `t` in `wordV`. -/
theorem count_true_wordU (t m q : ℕ) : (wordU t m q).count true = t + m * q := by
  simp [wordU, List.count_replicate]

theorem count_true_wordV (t m q : ℕ) : (wordV t m q).count true = t := by
  simp [wordV, List.count_replicate]

variable {t q : ℕ}

/-- The two words have the same image under every homomorphism (given by the images of the two
letters). -/
theorem prod_map_wordU_eq (h : ∀ x : M, x ^ (t + q) = x ^ t) (m : ℕ) (f : Bool → M) :
    ((wordU t m q).map f).prod = ((wordV t m q).map f).prod := by
  simp only [wordU, wordV, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate]
  rw [pow_add_mul_eq h, pow_add_mul_eq h]

/-- The same for the reversed words (a sweep in the other direction). -/
theorem prod_map_reverse_wordU_eq (h : ∀ x : M, x ^ (t + q) = x ^ t) (m : ℕ) (f : Bool → M) :
    ((wordU t m q).reverse.map f).prod = ((wordV t m q).reverse.map f).prod := by
  simp only [wordU, wordV, List.reverse_append, List.reverse_replicate, List.map_append,
    List.map_replicate, List.prod_append, List.prod_replicate]
  rw [pow_add_mul_eq h, pow_add_mul_eq h]

/-- One sweep: its direction, the image of each letter, and the constant emitted after it. -/
structure Sweep (M : Type*) where
  up : Bool
  phi : Bool → M
  after : M

/-- The value a sweep contributes on the word `w`. -/
def sweepVal (s : Sweep M) (w : List Bool) : M :=
  (if s.up then (w.map s.phi).prod else (w.reverse.map s.phi).prod) * s.after

/-- The value `s₀ Φ₁(w) s₁ ⋯ Φⱼ(w) sⱼ` of a program on the input built from the word `w`. -/
def value (s0 : M) (sw : List (Sweep M)) (w : List Bool) : M :=
  s0 * (sw.map (fun s => sweepVal s w)).prod

/-- The program takes the same value on the inputs built from the two words. -/
theorem value_wordU_eq (h : ∀ x : M, x ^ (t + q) = x ^ t) (m : ℕ) (s0 : M) (sw : List (Sweep M)) :
    value s0 sw (wordU t m q) = value s0 sw (wordV t m q) := by
  unfold value
  congr 2
  apply List.map_congr_left
  intro s _
  unfold sweepVal
  split_ifs
  · rw [prod_map_wordU_eq h]
  · rw [prod_map_reverse_wordU_eq h]

end Identity

/-! ### Step 3: the chain lemma -/

section Chain

variable {n : ℕ} {κ : Type*}

/-- `PChain c p q j`: there are `i₀ < i₁ < ⋯ < i_q = j` with every consecutive pair coloured `p`. -/
inductive PChain (c : Fin n → Fin n → κ) (p : κ) : ℕ → Fin n → Prop
  | zero (j : Fin n) : PChain c p 0 j
  | step {q : ℕ} {i j : Fin n} : PChain c p q i → i < j → c i j = p → PChain c p (q + 1) j

open Classical in
/-- The largest `q ≤ r` such that a `p`-coloured chain with `q` steps ends at `j`. -/
noncomputable def tau (c : Fin n → Fin n → κ) (r : ℕ) (j : Fin n) (p : κ) : ℕ :=
  Nat.findGreatest (fun q => PChain c p q j) r

open Classical in
theorem tau_spec (c : Fin n → Fin n → κ) (r : ℕ) (j : Fin n) (p : κ) :
    PChain c p (tau c r j p) j :=
  Nat.findGreatest_spec (P := fun q => PChain c p q j) (Nat.zero_le r) (PChain.zero j)

open Classical in
theorem le_tau (c : Fin n → Fin n → κ) (r : ℕ) (j : Fin n) (p : κ) {q : ℕ} (hq : q ≤ r)
    (h : PChain c p q j) : q ≤ tau c r j p :=
  Nat.le_findGreatest (P := fun q => PChain c p q j) hq h

/-- If no monochromatic chain has `r` steps, there are at most `r ^ (number of colours)` points. -/
theorem card_le_of_no_chain [Fintype κ] (c : Fin n → Fin n → κ) (r : ℕ)
    (hno : ∀ p q j, PChain c p q j → q < r) : n ≤ r ^ Fintype.card κ := by
  classical
  have hlt : ∀ j p, tau c r j p < r := fun j p => hno p _ j (tau_spec c r j p)
  let T : Fin n → κ → Fin r := fun j p => ⟨tau c r j p, hlt j p⟩
  have key : ∀ j1 j2 : Fin n, j1 < j2 → T j1 ≠ T j2 := by
    intro j1 j2 h12 heq
    have hch : PChain c (c j1 j2) (tau c r j1 (c j1 j2) + 1) j2 :=
      PChain.step (tau_spec c r j1 (c j1 j2)) h12 rfl
    have hle := le_tau c r j2 (c j1 j2) (hlt j1 (c j1 j2)) hch
    have hv : tau c r j1 (c j1 j2) = tau c r j2 (c j1 j2) :=
      congrArg (fun f => (f (c j1 j2)).val) heq
    omega
  have hinj : Function.Injective T := by
    intro j1 j2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j1 j2 h heq
    · exact key j2 j1 h heq.symm
  have := Fintype.card_le_of_injective T hinj
  simpa using this

theorem PChain.shorter {c : Fin n → Fin n → κ} {p : κ} {q : ℕ} {j : Fin n}
    (h : PChain c p (q + 1) j) : ∃ i, PChain c p q i := by
  cases h with
  | step h' _ _ => exact ⟨_, h'⟩

theorem PChain.exact {c : Fin n → Fin n → κ} {p : κ} (r : ℕ) :
    ∀ (d : ℕ) (j : Fin n), PChain c p (r + d) j → ∃ i, PChain c p r i := by
  intro d
  induction d with
  | zero => intro j h; exact ⟨j, h⟩
  | succ d ih =>
    intro j h
    obtain ⟨i, hi⟩ := PChain.shorter (q := r + d) h
    exact ih i hi

/-- The chain lemma (Barrington–Straubing, Lemma 3.1): with more than `r ^ C` points and `C`
colours, some colour has a chain with exactly `r` steps. -/
theorem exists_chain [Fintype κ] (c : Fin n → Fin n → κ) (r : ℕ)
    (h : r ^ Fintype.card κ < n) : ∃ p j, PChain c p r j := by
  by_contra hne
  have hno : ∀ p q j, PChain c p q j → q < r := by
    intro p q j hc
    by_contra hq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hq)
    obtain ⟨i, hi⟩ := PChain.exact r d j hc
    exact hne ⟨p, i, hi⟩
  exact absurd (card_le_of_no_chain c r hno) (not_le.mpr h)

/-- A chain as a strictly increasing sequence of `q + 1` points. -/
theorem PChain.exists_fun {c : Fin n → Fin n → κ} {p : κ} {q : ℕ} {j : Fin n}
    (h : PChain c p q j) :
    ∃ a : Fin (q + 1) → Fin n, StrictMono a ∧ a (Fin.last q) = j ∧
      ∀ e : Fin q, c (a e.castSucc) (a e.succ) = p := by
  induction h with
  | zero j =>
    refine ⟨fun _ => j, ?_, rfl, fun e => e.elim0⟩
    intro x y hxy
    have hx := x.isLt
    have hy := y.isLt
    rw [Fin.lt_def] at hxy
    omega
  | @step q i j _ hlt hcol ih =>
    obtain ⟨a, ham, hal, hac⟩ := ih
    refine ⟨Fin.snoc (α := fun _ => Fin n) a j, ?_, by simp, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro e
      induction e using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hal]
        exact hlt
      | cast e =>
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact ham Fin.castSucc_lt_succ
    · intro e
      induction e using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hal]
        exact hcol
      | cast e =>
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hac e

/-- The chain lemma with the chain given as a sequence. -/
theorem exists_chain_fun [Fintype κ] (c : Fin n → Fin n → κ) (r : ℕ)
    (h : r ^ Fintype.card κ < n) :
    ∃ (p : κ) (a : Fin (r + 1) → Fin n), StrictMono a ∧
      ∀ e : Fin r, c (a e.castSucc) (a e.succ) = p := by
  obtain ⟨p, j, hc⟩ := exists_chain c r h
  obtain ⟨a, ham, _, hac⟩ := hc.exists_fun
  exact ⟨p, a, ham, hac⟩

end Chain

/-! ### Step 3: segment products on a monochromatic chain -/

section Segments

variable {M : Type*} [Monoid M] {P : Type*}

/-- If the value emitted on the segment between consecutive chain points depends on the letter
only (all pairs of the chain have one colour), the product over the chain's segments is the image
of the word under a homomorphism. `seg i j b` is the value on the segment `[i, j)` holding the
block of the letter `b`. -/
theorem segment_product {r : ℕ} (seg : P → P → Bool → M) (a : Fin (r + 1) → P) (φ : Bool → M)
    (hmono : ∀ (e : Fin r) (b : Bool), seg (a e.castSucc) (a e.succ) b = φ b) (w : Fin r → Bool) :
    (List.ofFn (fun e : Fin r => seg (a e.castSucc) (a e.succ) (w e))).prod =
      ((List.ofFn w).map φ).prod := by
  have hfun : (fun e : Fin r => seg (a e.castSucc) (a e.succ) (w e)) = φ ∘ w :=
    funext fun e => hmono e (w e)
  rw [hfun, List.map_ofFn]

/-- The same for a sweep that reads the segments in the opposite order. -/
theorem segment_product_reverse {r : ℕ} (seg : P → P → Bool → M) (a : Fin (r + 1) → P)
    (φ : Bool → M)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp393/lean/GapMCSPCore.lean · wm__gh_jkivilin_609e822c_1
    (hmono : ∀ (e : Fin r) (b : Bool), seg (a e.castSucc) (a e.succ) b = φ b) (w : Fin r → Bool) :
    (List.ofFn (fun e : Fin r => seg (a e.castSucc) (a e.succ) (w e))).reverse.prod =
      ((List.ofFn w).reverse.map φ).prod := by
  have hfun : (fun e : Fin r => seg (a e.castSucc) (a e.succ) (w e)) = φ ∘ w :=
    funext fun e => hmono e (w e)
  rw [hfun, ← List.map_ofFn, List.map_reverse]

/-- `segment_product` for a word given as a list of the right length. -/
theorem segment_product_list {r : ℕ} (seg : P → P → Bool → M) (a : Fin (r + 1) → P) (φ : Bool → M)
    (hmono : ∀ (e : Fin r) (b : Bool), seg (a e.castSucc) (a e.succ) b = φ b) (w : List Bool)
    (hw : w.length = r) :
    (List.ofFn (fun e : Fin r => seg (a e.castSucc) (a e.succ) (w.get (e.cast hw.symm)))).prod =
      (w.map φ).prod := by
  subst hw
  have h := segment_product seg a φ hmono (fun e => w.get e)
  simpa [List.ofFn_get] using h

/-- Glue of Steps 3 and 4 for one upward sweep: on a monochromatic chain with `2t + mq` segments,
the product of the segment values is the same for the two words. -/
theorem segments_wordU_eq {t q : ℕ} (h : ∀ x : M, x ^ (t + q) = x ^ t) (m : ℕ) {r : ℕ}
    (seg : P → P → Bool → M) (a : Fin (r + 1) → P) (φ : Bool → M)
    (hmono : ∀ (e : Fin r) (b : Bool), seg (a e.castSucc) (a e.succ) b = φ b)
    (hu : (wordU t m q).length = r) (hv : (wordV t m q).length = r) :
    (List.ofFn (fun e : Fin r =>
        seg (a e.castSucc) (a e.succ) ((wordU t m q).get (e.cast hu.symm)))).prod =
      (List.ofFn (fun e : Fin r =>
        seg (a e.castSucc) (a e.succ) ((wordV t m q).get (e.cast hv.symm)))).prod := by
  rw [segment_product_list seg a φ hmono _ hu, segment_product_list seg a φ hmono _ hv,
    prod_map_wordU_eq h]

omit [Monoid M] in
/-- Bridge from the chain lemma to the segment hypothesis: `j` sweeps, values in a finite monoid.
Colour a pair by all its segment values; with more than `r ^ (|M| ^ (2j))` points there is a chain
on which every sweep's segment value depends on the letter only. -/
theorem exists_mono_segments [Fintype M] {j n : ℕ} (seg : Fin j → Fin n → Fin n → Bool → M)
    (r : ℕ) (h : r ^ (Fintype.card M ^ (j * 2)) < n) :
    ∃ (a : Fin (r + 1) → Fin n) (φ : Fin j → Bool → M), StrictMono a ∧
      ∀ (s : Fin j) (e : Fin r) (b : Bool), seg s (a e.castSucc) (a e.succ) b = φ s b := by
  classical
  have hc : Fintype.card (Fin j → Bool → M) = Fintype.card M ^ (j * 2) := by
    simp [← pow_mul, mul_comm]
  obtain ⟨p, a, ham, hac⟩ :=
    exists_chain_fun (κ := Fin j → Bool → M) (fun i k s b => seg s i k b) r (by rw [hc]; exact h)
  exact ⟨a, p, ham, fun s e b => congrFun (congrFun (hac e) s) b⟩

/-- The same with the number of sweeps only bounded: `j ≤ K`. -/
theorem exists_mono_segments_of_le [Fintype M] {j K n : ℕ} (hj : j ≤ K)
    (seg : Fin j → Fin n → Fin n → Bool → M) (r : ℕ) (hr : 1 ≤ r)
    (h : r ^ (Fintype.card M ^ (K * 2)) < n) :
    ∃ (a : Fin (r + 1) → Fin n) (φ : Fin j → Bool → M), StrictMono a ∧
      ∀ (s : Fin j) (e : Fin r) (b : Bool), seg s (a e.castSucc) (a e.succ) b = φ s b := by
  apply exists_mono_segments seg r
  have hM : 1 ≤ Fintype.card M := Fintype.card_pos_iff.mpr ⟨1⟩
  exact lt_of_le_of_lt
    (Nat.pow_le_pow_right hr (Nat.pow_le_pow_right hM (Nat.mul_le_mul_right 2 hj))) h

end Segments

/-! ### Step 5: counting -/

section Counting

/-- Union bound: if every table has at most `F` preimages under each map `X ch`, and the number of
chains times the number of bad tables times `F` is less than the number of content assignments,
some assignment gives a good table for every chain. -/
theorem exists_avoiding {Ω Ch T : Type*} [Fintype Ω] [Fintype Ch] [DecidableEq T]
    (X : Ch → Ω → T) (bad : Finset T) (F : ℕ)
    (hfib : ∀ ch t, (univ.filter (fun ω => X ch ω = t)).card ≤ F)
    (h : Fintype.card Ch * (bad.card * F) < Fintype.card Ω) : ∃ ω, ∀ ch, X ch ω ∉ bad := by
  classical
  by_contra hne
  have hall : ∀ ω, ∃ ch, X ch ω ∈ bad := by
    intro ω
    by_contra hω
    exact hne ⟨ω, fun ch hch => hω ⟨ch, hch⟩⟩
  have hsub : (univ : Finset Ω) ⊆ (univ : Finset Ch).biUnion
      (fun ch => bad.biUnion (fun t => univ.filter (fun ω => X ch ω = t))) := by
    intro ω _
    obtain ⟨ch, hch⟩ := hall ω
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨ch, X ch ω, hch, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((univ : Finset Ch).biUnion
      (fun ch => bad.biUnion (fun t => univ.filter (fun ω => X ch ω = t)))).card ≤
        Fintype.card Ch * (bad.card * F) := by
    calc _ ≤ ∑ ch : Ch, (bad.biUnion (fun t => univ.filter (fun ω => X ch ω = t))).card :=
          card_biUnion_le
      _ ≤ ∑ _ch : Ch, bad.card * F := by
          apply sum_le_sum
          intro ch _
          calc _ ≤ ∑ t ∈ bad, (univ.filter (fun ω => X ch ω = t)).card := card_biUnion_le
            _ ≤ ∑ _t ∈ bad, F := sum_le_sum (fun t _ => hfib ch t)
            _ = bad.card * F := by simp
      _ = Fintype.card Ch * (bad.card * F) := by simp [Finset.card_univ]
  rw [Finset.card_univ] at h1
  omega

/-- If the table is an injective function of a part `π ω` of the assignment, its fibres are no
larger than the fibres of `π`. -/
theorem fibre_le_of_factor {Ω B T : Type*} [Fintype Ω] [DecidableEq B] [DecidableEq T]
    (π : Ω → B) (g : B → T) (hg : Function.Injective g) (F : ℕ)
    (hπ : ∀ b, (univ.filter (fun ω => π ω = b)).card ≤ F) (t : T) :
    (univ.filter (fun ω => g (π ω) = t)).card ≤ F := by
  by_cases h : ∃ b, g b = t
  · obtain ⟨b, rfl⟩ := h
    have : (univ.filter (fun ω => g (π ω) = g b)) = univ.filter (fun ω => π ω = b) :=
      Finset.filter_congr (fun ω _ => hg.eq_iff)
    rw [this]
    exact hπ b
  · have : (univ.filter (fun ω => g (π ω) = t)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun ω _ hω => h ⟨π ω, hω⟩)
    rw [this]
    simp

/-- A circuit with `G` gates on `n` inputs is a list of `G` gates, each one of 3 kinds reading two
of the `G + n` wires; so at most `(3 (G+n)²)^G` tables are computed, whatever the evaluation map. -/
theorem card_image_circuits {T : Type*} [DecidableEq T] (G n : ℕ)
    (ev : (Fin G → Fin 3 × Fin (G + n) × Fin (G + n)) → T) :
    (univ.image ev).card ≤ (3 * ((G + n) * (G + n))) ^ G := by
  calc (univ.image ev).card ≤ (univ : Finset (Fin G → Fin 3 × Fin (G + n) × Fin (G + n))).card :=
        card_image_le
    _ = (3 * ((G + n) * (G + n))) ^ G := by simp [Finset.card_univ]

/-! #### Circuits, concretely -/

/-- The value of one gate on the list of wires computed so far: kind 0 is AND, 1 is OR, anything
else NOT (of its first argument). A wire that does not exist yet reads as `false`. -/
def gateVal {N : ℕ} (g : Fin 3 × Fin N × Fin N) (l : List Bool) : Bool :=
  if g.1 = 0 then l.getD g.2.1 false && l.getD g.2.2 false
  else if g.1 = 1 then l.getD g.2.1 false || l.getD g.2.2 false
  else !(l.getD g.2.1 false)

/-- The wires after `k` gates: the `n` inputs followed by the values of gates `0 .. k-1`. -/
def wires {G n : ℕ} (code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n)) (x : Fin n → Bool) :
    ℕ → List Bool
  | 0 => List.ofFn x
  | k + 1 =>
    if h : k < G then wires code x k ++ [gateVal (code ⟨k, h⟩) (wires code x k)]
    else wires code x k

/-- The truth table computed by a circuit with `G` gates: the value of its last wire. -/
def evalTable {G n : ℕ} (code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n)) :
    (Fin n → Bool) → Bool :=
  fun x => (wires code x G).getLastD false

/-- The tables computed by circuits with exactly `G` gates. -/
def tablesExact (G n : ℕ) : Finset ((Fin n → Bool) → Bool) :=
  univ.image (evalTable (G := G) (n := n))

/-- The tables computed by circuits with at most `G` gates. -/
def tablesAtMost (G n : ℕ) : Finset ((Fin n → Bool) → Bool) :=
  (range (G + 1)).biUnion (fun g => tablesExact g n)

private theorem wm__gh_jkivilin_609e822c_1 : True := trivial

theorem mem_tablesAtMost {G n : ℕ} {X : (Fin n → Bool) → Bool} :
    X ∈ tablesAtMost G n ↔
      ∃ g, g ≤ G ∧ ∃ code : Fin g → Fin 3 × Fin (g + n) × Fin (g + n), evalTable code = X := by
  simp [tablesAtMost, tablesExact]

theorem card_tablesExact_le (G n : ℕ) :
    (tablesExact G n).card ≤ (3 * ((G + n) * (G + n))) ^ G :=
  card_image_circuits G n evalTable

/-- At most `(G+1) (3 (G+n)²)^G` tables have circuits with at most `G` gates. -/
theorem card_tablesAtMost_le (G n : ℕ) :
    (tablesAtMost G n).card ≤ (G + 1) * (3 * ((G + n) * (G + n))) ^ G := by
  have hstep : ∀ g ∈ range (G + 1),
      (tablesExact g n).card ≤ (3 * ((G + n) * (G + n))) ^ G := by
    intro g hg
    have hgG : g ≤ G := Nat.lt_succ_iff.mp (mem_range.mp hg)
    have h1 := card_tablesExact_le g n
    have h2 : (3 * ((g + n) * (g + n))) ^ g ≤ (3 * ((G + n) * (G + n))) ^ g :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 3
        (Nat.mul_le_mul (Nat.add_le_add_right hgG n) (Nat.add_le_add_right hgG n))) g
    rcases Nat.eq_zero_or_pos (3 * ((G + n) * (G + n))) with h0 | hpos
    · have hG0 : G = 0 := by
        rcases Nat.eq_zero_or_pos G with h | h
        · exact h
        · exfalso
          have : 0 < 3 * ((G + n) * (G + n)) := by positivity
          omega
      have hg0 : g = 0 := by omega
      subst hg0
      subst hG0
      exact h1
    · exact h1.trans (h2.trans (Nat.pow_le_pow_right hpos hgG))
  calc (tablesAtMost G n).card ≤ ∑ g ∈ range (G + 1), (tablesExact g n).card := card_biUnion_le
    _ ≤ ∑ _g ∈ range (G + 1), (3 * ((G + n) * (G + n))) ^ G := sum_le_sum hstep
    _ = (G + 1) * (3 * ((G + n) * (G + n))) ^ G := by simp

open Classical in
/-- Circuit complexity: the least number of gates of a circuit computing `X`. -/
noncomputable def complexity {n : ℕ} (X : (Fin n → Bool) → Bool) : ℕ :=
  sInf {g | X ∈ tablesExact g n}

/-- A table of complexity at most `G` (that is computed by some circuit) is among the tables with
at most `G` gates. -/
theorem mem_tablesAtMost_of_complexity_le {n G : ℕ} {X : (Fin n → Bool) → Bool}
    (hne : ∃ g, X ∈ tablesExact g n) (h : complexity X ≤ G) : X ∈ tablesAtMost G n := by
  have hmem : X ∈ tablesExact (complexity X) n := Nat.sInf_mem (s := {g | X ∈ tablesExact g n}) hne
  simp only [tablesAtMost, mem_biUnion, mem_range]
  exact ⟨complexity X, Nat.lt_succ_iff.mpr h, hmem⟩

/-- The union bound against circuits: if chains × `(G+1)(3(G+n)²)^G` × fibre size is less than the
number of content assignments, some assignment gives, for every chain, a table with no circuit of
at most `G` gates. -/
theorem exists_avoiding_circuits {Ω Ch : Type*} [Fintype Ω] [Fintype Ch] {n : ℕ} (G : ℕ)
    (X : Ch → Ω → ((Fin n → Bool) → Bool)) (F : ℕ)
    (hfib : ∀ ch t, (univ.filter (fun ω => X ch ω = t)).card ≤ F)
    (h : Fintype.card Ch * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G * F) < Fintype.card Ω) :
    ∃ ω, ∀ ch, X ch ω ∉ tablesAtMost G n := by
  apply exists_avoiding X (tablesAtMost G n) F hfib
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right F (card_tablesAtMost_le G n))) h

end Counting

/-! ### Small instances showing the hypotheses can be met -/

section Sanity

/-- Five points and two colours: some colour has a chain with two steps. -/
example (c : Fin 5 → Fin 5 → Bool) :
    ∃ (p : Bool) (a : Fin 3 → Fin 5), StrictMono a ∧
      ∀ e : Fin 2, c (a e.castSucc) (a e.succ) = p :=
  exists_chain_fun c 2 (by simp)

/-- In the multiplicative monoid of `ZMod 2`, `x^(1+1) = x^1`; the two words have the same image
under every assignment of the two letters. -/
example (f : Bool → ZMod 2) (m : ℕ) :
    ((wordU 1 m 1).map f).prod = ((wordV 1 m 1).map f).prod :=
  prod_map_wordU_eq (by decide) m f

/-- A one-gate circuit on two inputs: AND of wires 0 and 1. -/
example : ∀ x : Fin 2 → Bool,
    evalTable (G := 1) (n := 2) (fun _ => (0, 0, 1)) x = (x 0 && x 1) := by decide

example : (wordU 2 3 1).count true = 5 ∧ (wordV 2 3 1).count true = 2 := by
  constructor <;> simp [count_true_wordU, count_true_wordV]

end Sanity

end SP393

#print axioms SP393.pow_add_mul_eq
#print axioms SP393.prod_map_wordU_eq
#print axioms SP393.prod_map_reverse_wordU_eq
#print axioms SP393.value_wordU_eq
#print axioms SP393.card_le_of_no_chain
#print axioms SP393.exists_chain
#print axioms SP393.PChain.exists_fun
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp393/lean/GapMCSPCore.lean · wm__gh_jkivilin_609e822c_2
#print axioms SP393.exists_chain_fun
#print axioms SP393.segment_product
#print axioms SP393.segment_product_reverse
#print axioms SP393.exists_avoiding
#print axioms SP393.fibre_le_of_factor
#print axioms SP393.card_image_circuits
#print axioms SP393.segment_product_list
#print axioms SP393.segments_wordU_eq
#print axioms SP393.exists_mono_segments
#print axioms SP393.exists_mono_segments_of_le
#print axioms SP393.card_tablesAtMost_le
#print axioms SP393.mem_tablesAtMost_of_complexity_le
#print axioms SP393.exists_avoiding_circuits

-- End of pathfinding/sp393/lean/GapMCSPCore.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_609e822c
