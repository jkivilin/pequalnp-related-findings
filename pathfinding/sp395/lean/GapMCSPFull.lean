import Mathlib

/-
  pathfinding/sp395/lean/GapMCSPFull.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_13ca31c7.
-/

/-!
# Gap-MCSP needs programs of length Ω(N log log N) over a fixed finite monoid

A formalization of the theorem of side project 392 (`side-project392_workdir/PROOF.md`), which
transports the threshold lower bound of Barrington and Straubing, "Superlinear lower bounds for
bounded-width branching programs" (JCSS 1995), to the gap version of the minimum circuit size
problem.

Main statement, `gapMCSP_program_lower_bound`: for every finite monoid `S` and every real `c > 2`
there is `n₀` such that for all `n ≥ n₀`, every program over `S` on the `N = 2 ^ n` positions of a
truth table, of length at most `κ N log₂ n` with `κ = 1 / (4 log₂ (3 |S|))`, takes the same value on
a truth table of circuit complexity at most `n ^ c` and on one of circuit complexity at least
`2 n ^ c`. Variants: `gapMCSP_program_same_value` (strict lower bound), `no_program_decides_gapMCSP`
(with an accepting set), `gapMCSP_program_lower_bound_fin` (positions numbered `0, …, N - 1`).

A second, shorter proof (the Remark at the end of PROOF.md) gives more,
`gapMCSP_program_general`: for every `c > 1` and all reals `A`, `c'`, the same holds with
complexity at most `n ^ c` against complexity above `A n ^ c'`. Its consequences:
`gapMCSP_program_lower_bound_of_one_lt` (the theorem for every `c > 1`), `no_program_decides_MCSP`
(exact MCSP at the threshold `n ^ c`), and Corollary 1 for branching programs of bounded width:
`gapMCSP_branching_program_lower_bound` (oblivious) and `gapMCSP_nonoblivious_bp_lower_bound`
(levelled, not oblivious; simulated by `w` oblivious sublevels on `2w` states per level).

Definitions used in the statement:
* `progVal P X`: a program is a list of instructions `(i, f)`, `f : Bool → S`; its value on `X` is
  the product of the `f (X i)` in order.
* `complexity X`: the least number of gates of a well-formed circuit (`WellFormed`, `evalTable`)
  with AND and OR gates of fan-in 2 and NOT gates whose last gate computes `X`.

Structure of the proof (steps as in PROOF.md):
* Step 1, `few_reads`: more than half of the positions are read at most `K` times.
* Step 2, `sweep_lemma` (Cai–Lipton; Barrington–Straubing Lemma 4.1): `L` of them are read in at
  most `K` weakly monotone runs, with `|J| < 2 (L + 1) ^ (3 ^ (K - 1))`.
* Step 3, `sweep_value_up`, `sweep_value_down`, `exists_chain_same`: blocks on a grid, the chain
  lemma `exists_chain` (Barrington–Straubing Lemma 3.1), and the value of the program on the input
  built from a word.
* Step 4, `prod_map_wordU_eq`: the words `1^(t+mq) 0^t` and `1^t 0^(t+mq)` have the same image.
* Step 5, `complexity_le_of_support` (a table with `W` ones has a DNF circuit with at most
  `W n + n` gates), `card_fibre_le`, `exists_avoiding_circuits` (union bound over chains against
  the count of circuits), assembled in `core`.
* Step 6, `count_condition`, `chain_condition`, `eventually_bound`, `exists_l_G`,
  `grid_exponent_bound`, `main_at`: the parameters and the asymptotic inequalities.

* The second proof: `exists_hard_subset` (a set `R` of positions, at least half of the positions
  read few times, such that no table with at least `W` ones, all inside `R`, has a small circuit:
  counting over subsets), `core_embed` (Steps 1–4 with blocks of length 1 inside `R`),
  `main_embed_at`.

The first sections (the two words, the chain lemma, segment products, counting) are the file
`GapMCSPCore.lean` of side project 393.
-/

namespace SP395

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_1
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

private theorem wm__gh_jkivilin_13ca31c7_1 : True := trivial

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

/-! ### Step 2: the sweeping lemma (Cai–Lipton) -/

section Sweep

variable {ι : Type*}

/-- In the positions `[lo, hi)` that lie in `A`, the reads of the points `e 0, e 1, …` are weakly
monotone in the index: increasing if `up`, decreasing otherwise. -/
def Mono (σ : ℕ → ι) (A : Finset ℕ) {L : ℕ} (e : Fin L → ι) (up : Bool) (lo hi : ℕ) : Prop :=
  ∀ p p', lo ≤ p → p < p' → p' < hi → p ∈ A → p' ∈ A → ∀ a b : Fin L, σ p = e a → σ p' = e b →
    if up then a ≤ b else b ≤ a

theorem Mono.comp {σ : ℕ → ι} {A : Finset ℕ} {L L' : ℕ} {e : Fin L → ι} {up : Bool} {lo hi : ℕ}
    (h : Mono σ A e up lo hi) (g : Fin L' → Fin L) (hg : StrictMono g) :
    Mono σ A (e ∘ g) up lo hi := by
  intro p p' h1 h2 h3 h4 h5 a b ha hb
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_2
  have := h p p' h1 h2 h3 h4 h5 (g a) (g b) ha hb
  cases up
  · simpa [hg.le_iff_le] using this
  · simpa [hg.le_iff_le] using this

private theorem wm__gh_jkivilin_13ca31c7_2 : True := trivial

theorem Mono.of_rev {σ : ℕ → ι} {A : Finset ℕ} {L : ℕ} {e : Fin L → ι} {up : Bool} {lo hi : ℕ}
    (h : Mono σ A (e ∘ Fin.rev) up lo hi) : Mono σ A e (!up) lo hi := by
  intro p p' h1 h2 h3 h4 h5 a b ha hb
  have := h p p' h1 h2 h3 h4 h5 (Fin.rev a) (Fin.rev b) (by simpa using ha) (by simpa using hb)
  cases up
  · simpa [Fin.rev_le_rev] using this
  · simpa [Fin.rev_le_rev] using this

theorem Mono.vacuous {σ : ℕ → ι} {A : Finset ℕ} {L : ℕ} {e : Fin L → ι} {up : Bool} {lo hi : ℕ}
    (h : hi ≤ lo + 1) : Mono σ A e up lo hi := by
  intro p p' h1 h2 h3
  omega

/-- A "star or path" dichotomy: either some point has `s` later points not related to it, or
there is a path of `q` related steps, as long as `q * s` is less than the number of points. -/
theorem star_or_path {m : ℕ} (E : Fin m → Fin m → Prop) (s q : ℕ) (hqs : q * s < m) :
    (∃ i : Fin m, ∃ T : Finset (Fin m), s ≤ T.card ∧ ∀ i' ∈ T, i < i' ∧ ¬ E i i') ∨
    (∃ c : Fin (q + 1) → Fin m, StrictMono c ∧ ∀ k : Fin q, E (c k.castSucc) (c k.succ)) := by
  classical
  by_cases hstar : ∃ i : Fin m, ∃ T : Finset (Fin m), s ≤ T.card ∧ ∀ i' ∈ T, i < i' ∧ ¬ E i i'
  · exact Or.inl hstar
  · right
    have key : ∀ q, q * s < m → ∃ c : Fin (q + 1) → Fin m, StrictMono c ∧
        (∀ k : Fin q, E (c k.castSucc) (c k.succ)) ∧ (c (Fin.last q)).val ≤ q * s := by
      intro q
      induction q with
      | zero =>
        intro h
        refine ⟨fun _ => ⟨0, by omega⟩, ?_, fun k => k.elim0, by simp⟩
        intro a b hab
        have ha := a.isLt
        have hb := b.isLt
        rw [Fin.lt_def] at hab
        omega
      | succ q ih =>
        intro h
        have e1 : (q + 1) * s = q * s + s := by ring
        have h' : q * s < m := by omega
        obtain ⟨c, hc, hE, hl⟩ := ih h'
        have hb : (c (Fin.last q)).val + s < m := by omega
        have hW : (Finset.Ioc (c (Fin.last q)) ⟨(c (Fin.last q)).val + s, hb⟩).card = s := by
          simp
        have hex : ∃ i' ∈ Finset.Ioc (c (Fin.last q)) ⟨(c (Fin.last q)).val + s, hb⟩,
            E (c (Fin.last q)) i' := by
          by_contra hne
          push Not at hne
          exact hstar ⟨c (Fin.last q), _, hW.ge,
            fun i' hi' => ⟨(Finset.mem_Ioc.mp hi').1, hne i' hi'⟩⟩
        obtain ⟨i', hi'W, hEi⟩ := hex
        have hlt : c (Fin.last q) < i' := (Finset.mem_Ioc.mp hi'W).1
        have hle : i'.val ≤ (c (Fin.last q)).val + s := (Finset.mem_Ioc.mp hi'W).2
        refine ⟨Fin.snoc (α := fun _ => Fin m) c i', ?_, ?_, ?_⟩
        · rw [Fin.strictMono_iff_lt_succ]
          intro k
          induction k using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
            exact hlt
          | cast k =>
            rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
            exact hc Fin.castSucc_lt_succ
        · intro k
          induction k using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
            exact hEi
          | cast k =>
            rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
            exact hE k
        · rw [Fin.snoc_last]
          omega
    obtain ⟨c, hc, hE, _⟩ := key q hqs
    exact ⟨c, hc, hE⟩

theorem exists_cbrt (M : ℕ) : ∃ a, a ^ 3 ≤ M ∧ M < (a + 1) ^ 3 := by
  induction M with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨a, h1, h2⟩ := ih
    by_cases h : M + 1 < (a + 1) ^ 3
    · exact ⟨a, by omega, h⟩
    · refine ⟨a + 1, by omega, ?_⟩
      have h3 : (a + 1) ^ 3 < (a + 1 + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      omega

/-- The chain lemma with a separate length for each colour: if no chain of colour `p` has
`r p` steps, there are at most `∏ p, r p` points. -/
theorem card_le_of_no_chain_pi {n : ℕ} {κ : Type*} [Fintype κ] (c : Fin n → Fin n → κ)
    (r : κ → ℕ) (hno : ∀ p q j, PChain c p q j → q < r p) : n ≤ ∏ p, r p := by
  classical
  have hlt : ∀ j p, tau c (r p) j p < r p := fun j p => hno p _ j (tau_spec c (r p) j p)
  have key : ∀ j1 j2 : Fin n, j1 < j2 →
      (fun p => (⟨tau c (r p) j1 p, hlt j1 p⟩ : Fin (r p))) ≠
        (fun p => (⟨tau c (r p) j2 p, hlt j2 p⟩ : Fin (r p))) := by
    intro j1 j2 h12 heq
    have hch : PChain c (c j1 j2) (tau c (r (c j1 j2)) j1 (c j1 j2) + 1) j2 :=
      PChain.step (tau_spec c _ j1 (c j1 j2)) h12 rfl
    have hle := le_tau c (r (c j1 j2)) j2 (c j1 j2) (hlt j1 (c j1 j2)) hch
    have hv : tau c (r (c j1 j2)) j1 (c j1 j2) = tau c (r (c j1 j2)) j2 (c j1 j2) :=
      congrArg Fin.val (congrFun heq (c j1 j2))
    omega
  have hinj : Function.Injective
      (fun (j : Fin n) (p : κ) => (⟨tau c (r p) j p, hlt j p⟩ : Fin (r p))) := by
    intro j1 j2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j1 j2 h heq
    · exact key j2 j1 h heq.symm
  have := Fintype.card_le_of_injective _ hinj
  simpa using this

/-- Erdős–Szekeres in the form used here: among more than `r₁ r₂` points with pairs coloured by
`Bool`, there is a chain with `r₁` steps of colour `false` or one with `r₂` steps of colour
`true`. -/
theorem exists_chain_two {n : ℕ} (c : Fin n → Fin n → Bool) (r₁ r₂ : ℕ) (h : r₁ * r₂ < n) :
    (∃ a : Fin (r₁ + 1) → Fin n, StrictMono a ∧
      ∀ e : Fin r₁, c (a e.castSucc) (a e.succ) = false) ∨
    (∃ a : Fin (r₂ + 1) → Fin n, StrictMono a ∧
      ∀ e : Fin r₂, c (a e.castSucc) (a e.succ) = true) := by
  by_contra hne
  have h1 : ¬ ∃ a : Fin (r₁ + 1) → Fin n, StrictMono a ∧
      ∀ e : Fin r₁, c (a e.castSucc) (a e.succ) = false := fun h => hne (Or.inl h)
  have h2 : ¬ ∃ a : Fin (r₂ + 1) → Fin n, StrictMono a ∧
      ∀ e : Fin r₂, c (a e.castSucc) (a e.succ) = true := fun h => hne (Or.inr h)
  have hno : ∀ (p : Bool) q j, PChain c p q j → q < (fun p : Bool => if p then r₂ else r₁) p := by
    intro p
    cases p with
    | false =>
      intro q j hc
      simp only [Bool.false_eq_true, ite_false]
      by_contra hq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hq)
      obtain ⟨i, hi⟩ := PChain.exact r₁ d j hc
      obtain ⟨a, ham, _, hac⟩ := hi.exists_fun
      exact h1 ⟨a, ham, hac⟩
    | true =>
      intro q j hc
      simp only [ite_true]
      by_contra hq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hq)
      obtain ⟨i, hi⟩ := PChain.exact r₂ d j hc
      obtain ⟨a, ham, _, hac⟩ := hi.exists_fun
      exact h2 ⟨a, ham, hac⟩
  have := card_le_of_no_chain_pi c (fun p : Bool => if p then r₂ else r₁) hno
  rw [Fintype.prod_bool] at this
  simp only [ite_true, Bool.false_eq_true, ite_false] at this
  rw [Nat.mul_comm] at this
  omega

/-- One step of the Cai–Lipton argument on the last segment `[lo, hi)`. The reads in `A₀` are
weakly increasing; `A` has in addition at most one later read `y a` of each point `e a`. Then a
subfamily of at least the cube root of the size is read in at most two monotone runs. -/
theorem extend_last {M : ℕ} (σ : ℕ → ι) (A₀ A : Finset ℕ) (e : Fin M → ι) (lo hi : ℕ)
    (hlohi : lo ≤ hi) (he : Function.Injective e)
    (hbase : Mono σ A₀ e true lo hi)
    (y z : Fin M → ℕ)
    (hz : ∀ a, z a ∈ A₀ ∧ lo ≤ z a ∧ z a < hi ∧ σ (z a) = e a)
    (hy : ∀ a, y a ∈ A ∧ y a < hi ∧ σ (y a) = e a)
    (hA : ∀ p ∈ A, lo ≤ p → p < hi → ∀ a, σ p = e a → p ∈ A₀ ∨ p = y a)
    (hlast : ∀ p ∈ A, lo ≤ p → p < hi → ∀ a, σ p = e a → p ≤ y a)
    (hsub : A₀ ⊆ A) :
    ∃ (L : ℕ) (g : Fin L → Fin M) (mid : ℕ) (u₁ u₂ : Bool), StrictMono g ∧ M + 1 ≤ (L + 1) ^ 3 ∧
      lo ≤ mid ∧ mid ≤ hi ∧ Mono σ A (e ∘ g) u₁ lo mid ∧ Mono σ A (e ∘ g) u₂ mid hi ∧
      ∀ a, mid ≤ y (g a) := by
  classical
  have hzy : ∀ a, z a ≤ y a := fun a =>
    hlast (z a) (hsub (hz a).1) (hz a).2.1 (hz a).2.2.1 a (hz a).2.2.2
  have hloy : ∀ a, lo ≤ y a := fun a => (hz a).2.1.trans (hzy a)
  have hyinj : Function.Injective y := by
    intro a b hab
    apply he
    rw [← (hy a).2.2, ← (hy b).2.2, hab]
  have hb : ∀ p p', lo ≤ p → p < p' → p' < hi → p ∈ A₀ → p' ∈ A₀ → ∀ a b, σ p = e a →
      σ p' = e b → a ≤ b := by
    intro p p' h1 h2 h3 h4 h5 a b ha hb
    simpa using hbase p p' h1 h2 h3 h4 h5 a b ha hb
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    exact ⟨0, Fin.elim0, lo, true, true, fun a => a.elim0, by norm_num, le_rfl, hlohi,
      Mono.vacuous (by omega), fun p p' _ _ _ _ _ a => a.elim0, fun a => a.elim0⟩
  obtain ⟨q, hq1, hq2⟩ : ∃ q, (q + 1) ^ 3 ≤ M ∧ M < (q + 2) ^ 3 := by
    obtain ⟨a, ha1, ha2⟩ := exists_cbrt M
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      simp at ha2
      omega
    · exact ⟨a - 1, by rwa [Nat.sub_add_cancel h0], by
        have e : a - 1 + 2 = a + 1 := by omega
        rwa [e]⟩
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = (q + 1) * (q + 1) :=
    ⟨(q + 1) * (q + 1) - 1, by have : 0 < (q + 1) * (q + 1) := by positivity
                               omega⟩
  have hqr : q * r < M := by
    have e : (q + 1) ^ 3 = (q + 1) * (r + 1) := by rw [hr]; ring
    nlinarith
  have hbnd : ∀ L, q + 1 ≤ L → M + 1 ≤ (L + 1) ^ 3 := by
    intro L hL
    have := Nat.pow_le_pow_left (by omega : q + 2 ≤ L + 1) 3
    omega
  have hqs : q * (q + 1) < r + 1 := by
    rw [hr]
    nlinarith
  rcases exists_chain_two (fun i i' => decide (y i < y i')) q r hqr with
    ⟨a₁, ha₁, hcol⟩ | ⟨a₁, ha₁, hcol⟩
  · have hanti' : StrictAnti (fun k => y (a₁ k)) := by
      rw [Fin.strictAnti_iff_succ_lt]
      intro k
      have h1 := hcol k
      simp only [decide_eq_false_iff_not, not_lt] at h1
      have h2 : y (a₁ k.succ) ≠ y (a₁ k.castSucc) := fun h =>
        absurd (ha₁.injective (hyinj h)) (Fin.castSucc_lt_succ (i := k)).ne'
      exact lt_of_le_of_ne h1 h2
    have hanti : ∀ k k', k ≤ k' → y (a₁ k') ≤ y (a₁ k) := fun k k' h => hanti'.antitone h
    have hmidhi : y (a₁ (Fin.last q)) < hi := (hy _).2.1
    refine ⟨q + 1, a₁, y (a₁ (Fin.last q)), true, false, ha₁, ?_, hloy _, hmidhi.le, ?_, ?_, ?_⟩
    · exact hbnd _ le_rfl
    · intro p p' h1 h2 h3 h4 h5 a b ha hb'
      have hp : p ∈ A₀ := by
        rcases hA p h4 h1 (by omega) (a₁ a) ha with h | h
        · exact h
        · exfalso
          have := hanti a (Fin.last q) (Fin.le_last a)
          omega
      have hp' : p' ∈ A₀ := by
        rcases hA p' h5 (by omega) (by omega) (a₁ b) hb' with h | h
        · exact h
        · exfalso
          have := hanti b (Fin.last q) (Fin.le_last b)
          omega
      have := hb p p' h1 h2 (by omega) hp hp' _ _ ha hb'
      simpa [ha₁.le_iff_le] using this
    · have hpy : ∀ p ∈ A, y (a₁ (Fin.last q)) ≤ p → p < hi → ∀ a, σ p = e (a₁ a) →
          p = y (a₁ a) := by
        intro p hpA hp1 hp2 a ha
        have hlop : lo ≤ p := le_trans (hloy _) hp1
        rcases hA p hpA hlop hp2 _ ha with h | h
        · have hz1 := hz (a₁ (Fin.last q))
          have hz2 := hzy (a₁ (Fin.last q))
          rcases eq_or_lt_of_le (Fin.le_last a) with hal | hal
          · subst hal
            have := hlast p hpA hlop hp2 _ ha
            omega
          · exfalso
            have hne : z (a₁ (Fin.last q)) ≠ p := by
              intro hzp
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_3
              have h1 : e (a₁ (Fin.last q)) = e (a₁ a) := by rw [← hz1.2.2.2, hzp, ha]
              exact hal.ne' (ha₁.injective (he h1))
            have := hb (z (a₁ (Fin.last q))) p hz1.2.1 (by omega) hp2 hz1.1 h _ _ hz1.2.2.2 ha
            exact absurd (ha₁.le_iff_le.mp this) (not_le.mpr hal)
        · exact h
      intro p p' h1 h2 h3 h4 h5 a b ha hb'
      have e1 := hpy p h4 h1 (by omega) a ha
      have e2 := hpy p' h5 (by omega) h3 b hb'
      have hlt : y (a₁ a) < y (a₁ b) := by omega
      have : b < a := by
        by_contra hba
        have := hanti a b (not_lt.mp hba)
        omega
      simpa using this.le
    · intro a
      exact hanti a (Fin.last q) (Fin.le_last a)
  · have hmono' : StrictMono (fun k => y (a₁ k)) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro k
      have h1 := hcol k
      simpa using h1
    have hmono : ∀ k k', k < k' → y (a₁ k) < y (a₁ k') := fun k k' h => hmono' h
    have hmonole : ∀ k k', k ≤ k' → y (a₁ k) ≤ y (a₁ k') := fun k k' h => hmono'.monotone h
    have hmonolt : ∀ k k', y (a₁ k) < y (a₁ k') → k < k' := by
      intro k k' h
      by_contra hk
      have := hmonole k' k (not_lt.mp hk)
      omega
    rcases star_or_path (fun k k' : Fin (r + 1) => ∀ p ∈ A, lo ≤ p → p < hi → σ p = e (a₁ k') →
        y (a₁ k) < p) (q + 1) q hqs with ⟨i, T, hT, hTi⟩ | ⟨c, hc, hE⟩
    · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have htsT : T.max' hTne ∈ T := T.max'_mem hTne
      have hTmax : ∀ k ∈ T, k ≤ T.max' hTne := fun k hk => T.le_max' k hk
      generalize T.max' hTne = ts at htsT hTmax
      have hits : i < ts := (hTi ts htsT).1
      have hnE := (hTi ts htsT).2
      push Not at hnE
      obtain ⟨ps, hpsA, hps1, hps2, hps3, hps4⟩ := hnE
      have hyi_lt : y (a₁ i) < y (a₁ ts) := hmono _ _ hits
      have hpsA₀ : ps ∈ A₀ := by
        rcases hA ps hpsA hps1 hps2 (a₁ ts) hps3 with h | h
        · exact h
        · omega
      have hps_ne : ps ≠ y (a₁ i) := by
        intro h
        have h1 : e (a₁ ts) = e (a₁ i) := by rw [← hps3, h, (hy _).2.2]
        exact hits.ne' (ha₁.injective (he h1))
      have hps_lt : ps < y (a₁ i) := lt_of_le_of_ne hps4 hps_ne
      have hiT : i ∉ T.erase ts := fun h => (lt_irrefl i) ((hTi i (Finset.mem_of_mem_erase h)).1)
      have hT'card : (insert i (T.erase ts)).card = T.card := by
        rw [Finset.card_insert_of_notMem hiT, Finset.card_erase_of_mem htsT]
        have := Finset.card_pos.mpr hTne
        omega
      have hT'mem : ∀ k ∈ insert i (T.erase ts), i ≤ k ∧ k < ts := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h | h
        · subst h; exact ⟨le_rfl, hits⟩
        · have hkT := Finset.mem_of_mem_erase h
          exact ⟨(hTi k hkT).1.le, lt_of_le_of_ne (hTmax k hkT) (Finset.ne_of_mem_erase h)⟩
      generalize insert i (T.erase ts) = T' at hT'card hT'mem
      have hg₂ : ∀ a, i ≤ T'.orderEmbOfFin rfl a ∧ T'.orderEmbOfFin rfl a < ts :=
        fun a => hT'mem _ (T'.orderEmbOfFin_mem rfl a)
      have hg₂mono : StrictMono (T'.orderEmbOfFin rfl) := (T'.orderEmbOfFin rfl).strictMono
      generalize T'.orderEmbOfFin rfl = g₂ at hg₂ hg₂mono
      have hmidhi : y (a₁ i) < hi := (hy _).2.1
      have hyge : ∀ a, y (a₁ i) ≤ y (a₁ (g₂ a)) := fun a => hmonole _ _ (hg₂ a).1
      refine ⟨T'.card, fun a => a₁ (g₂ a), y (a₁ i), true, true, ha₁.comp hg₂mono,
        hbnd _ (by omega), hloy _, hmidhi.le, ?_, ?_, hyge⟩
      · intro p p' h1 h2 h3 h4 h5 a b ha hb'
        have hp : p ∈ A₀ := by
          rcases hA p h4 h1 (by omega) (a₁ (g₂ a)) ha with h | h
          · exact h
          · have := hyge a
            omega
        have hp' : p' ∈ A₀ := by
          rcases hA p' h5 (by omega) (by omega) (a₁ (g₂ b)) hb' with h | h
          · exact h
          · have := hyge b
            omega
        have := hb p p' h1 h2 (by omega) hp hp' _ _ ha hb'
        have := hg₂mono.le_iff_le.mp (ha₁.le_iff_le.mp this)
        simpa using this
      · have hpy : ∀ p ∈ A, y (a₁ i) ≤ p → p < hi → ∀ a, σ p = e (a₁ (g₂ a)) →
            p = y (a₁ (g₂ a)) := by
          intro p hpA hp1 hp2 a ha
          rcases hA p hpA (le_trans (hloy _) hp1) hp2 _ ha with h | h
          · exfalso
            have := hb ps p hps1 (by omega) hp2 hpsA₀ h _ _ hps3 ha
            have := ha₁.le_iff_le.mp this
            exact absurd (hg₂ a).2 (not_lt.mpr this)
          · exact h
        intro p p' h1 h2 h3 h4 h5 a b ha hb'
        have e1 := hpy p h4 h1 (by omega) a ha
        have e2 := hpy p' h5 (by omega) h3 b hb'
        have hlt : y (a₁ (g₂ a)) < y (a₁ (g₂ b)) := by omega
        have := hg₂mono.lt_iff_lt.mp (hmonolt _ _ hlt)
        simpa using this.le
    · refine ⟨q + 1, fun a => a₁ (c a), lo, true, true, ha₁.comp hc, hbnd _ le_rfl, le_rfl, hlohi,
        Mono.vacuous (by omega), ?_, fun a => hloy _⟩
      intro p p' h1 h2 h3 h4 h5 a b ha hb'
      by_contra hab
      simp only [ite_true, not_le] at hab
      have ha0 : a ≠ 0 := fun h => by subst h; exact absurd hab (Fin.not_lt_zero b)
      obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha0
      have hba' : b ≤ a'.castSucc := Fin.le_castSucc_iff.mpr hab
      have h6 : y (a₁ (c a'.castSucc)) < p := hE a' p h4 h1 (by omega) ha
      have h7 : y (a₁ (c b)) ≤ y (a₁ (c a'.castSucc)) := hmonole _ _ (hc.monotone hba')
      have h8 : p' ≤ y (a₁ (c b)) := hlast p' h5 (by omega) h3 _ hb'
      omega

variable [DecidableEq ι]

/-- The number of positions of `A` at which `x` is read. -/
def occ (σ : ℕ → ι) (A : Finset ℕ) (x : ι) : ℕ := (A.filter (fun p => σ p = x)).card

/-- The last position of `A` at which `x` is read (0 if there is none). -/
def lastOcc (σ : ℕ → ι) (A : Finset ℕ) (x : ι) : ℕ :=
  if h : (A.filter (fun p => σ p = x)).Nonempty then (A.filter (fun p => σ p = x)).max' h else 0

private theorem wm__gh_jkivilin_13ca31c7_3 : True := trivial

theorem lastOcc_spec {σ : ℕ → ι} {A : Finset ℕ} {x : ι} (h : 1 ≤ occ σ A x) :
    lastOcc σ A x ∈ A ∧ σ (lastOcc σ A x) = x := by
  have hne : (A.filter (fun p => σ p = x)).Nonempty := Finset.card_pos.mp h
  have := Finset.max'_mem _ hne
  have e : lastOcc σ A x = (A.filter (fun p => σ p = x)).max' hne := by
    unfold lastOcc
    split
    · rfl
    · contradiction
  rw [e]
  simpa using this

theorem le_lastOcc {σ : ℕ → ι} {A : Finset ℕ} {x : ι} {p : ℕ} (hp : p ∈ A) (hx : σ p = x) :
    p ≤ lastOcc σ A x := by
  have hmem : p ∈ A.filter (fun p => σ p = x) := by simp [hp, hx]
  have e : lastOcc σ A x = (A.filter (fun p => σ p = x)).max' ⟨p, hmem⟩ := by
    unfold lastOcc
    split
    · rfl
    · exact absurd (⟨p, hmem⟩ : (A.filter (fun p => σ p = x)).Nonempty) ‹_›
  rw [e]
  exact Finset.le_max' _ _ hmem

theorem cuts_mono {c : ℕ → ℕ} {j : ℕ} (h : ∀ i < j, c i ≤ c (i + 1)) :
    ∀ i i', i ≤ i' → i' ≤ j → c i ≤ c i' := by
  intro i i' hii'
  induction i', hii' using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ i' hi' ih =>
    intro hj
    exact (ih (by omega)).trans (h i' (by omega))

/-- The sweeping lemma, core induction: if every point of `J` is read at least once and at most
`K + 1` times, a subfamily of size about `|J| ^ (1 / 3 ^ K)` is read in at most `K + 1` monotone
runs, and each of its points is read in the last run. -/
theorem sweep_core (K : ℕ) : ∀ (σ : ℕ → ι) (A : Finset ℕ) (R : ℕ) (J : Finset ι),
    (∀ p ∈ A, p < R) → (∀ x ∈ J, 1 ≤ occ σ A x ∧ occ σ A x ≤ K + 1) →
    ∃ (L : ℕ) (e : Fin L → ι) (j : ℕ) (c : ℕ → ℕ) (dir : ℕ → Bool),
      Function.Injective e ∧ (∀ a, e a ∈ J) ∧ J.card + 1 ≤ (L + 1) ^ (3 ^ K) ∧
      1 ≤ j ∧ j ≤ K + 1 ∧ c 0 = 0 ∧ c j = R ∧ (∀ i < j, c i ≤ c (i + 1)) ∧
      (∀ i < j, Mono σ A e (dir i) (c i) (c (i + 1))) ∧
      ∀ a, ∃ p ∈ A, c (j - 1) ≤ p ∧ σ p = e a := by
  induction K with
  | zero =>
    intro σ A R J hA hJ
    have huniq : ∀ p ∈ A, ∀ p' ∈ A, σ p ∈ J → σ p' = σ p → p' = p := by
      intro p hp p' hp' hx hpp
      have h1 := (hJ _ hx).2
      unfold occ at h1
      exact Finset.card_le_one.mp h1 p' (by simp [hp', hpp]) p (by simp [hp])
    have hcard : (A.filter (fun p => σ p ∈ J)).card = J.card := by
      have H : Set.MapsTo σ ↑(A.filter (fun p => σ p ∈ J)) ↑J :=
        fun p hp => (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      rw [Finset.card_eq_sum_card_fiberwise H, Finset.card_eq_sum_ones J]
      apply Finset.sum_congr rfl
      intro x hx
      have h2 : (A.filter (fun p => σ p ∈ J)).filter (fun p => σ p = x) =
          A.filter (fun p => σ p = x) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hx⟩, h3⟩
      rw [h2]
      have := hJ x hx
      unfold occ at this
      omega
    have hmemP : ∀ a, (A.filter (fun p => σ p ∈ J)).orderEmbOfFin rfl a ∈
        A.filter (fun p => σ p ∈ J) := fun a => Finset.orderEmbOfFin_mem _ rfl a
    have hoemono : StrictMono ((A.filter (fun p => σ p ∈ J)).orderEmbOfFin rfl) :=
      ((A.filter (fun p => σ p ∈ J)).orderEmbOfFin rfl).strictMono
    generalize (A.filter (fun p => σ p ∈ J)).orderEmbOfFin rfl = oe at hmemP hoemono
    have hoeA : ∀ a, oe a ∈ A := fun a => (Finset.mem_filter.mp (hmemP a)).1
    have hoeJ : ∀ a, σ (oe a) ∈ J := fun a => (Finset.mem_filter.mp (hmemP a)).2
    refine ⟨_, fun a => σ (oe a), 1, fun i => if i = 0 then 0 else R, fun _ => true, ?_, hoeJ,
      by rw [hcard]; simp, le_rfl, by omega, by simp, by simp, ?_, ?_, ?_⟩
    · intro a b hab
      exact hoemono.injective (huniq (oe b) (hoeA b) (oe a) (hoeA a) (hoeJ b) hab)
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp
    · intro i hi p p' h1 h2 h3 h4 h5 a b ha hb
      have e1 : p = oe a := huniq (oe a) (hoeA a) p h4 (hoeJ a) ha
      have e2 : p' = oe b := huniq (oe b) (hoeA b) p' h5 (hoeJ b) hb
      have : oe a < oe b := by omega
      simpa using (hoemono.lt_iff_lt.mp this).le
    · intro a
      exact ⟨oe a, hoeA a, by simp, rfl⟩
  | succ K ih =>
    intro σ A R J hA hJ
    have hsub : A.filter (fun p => ¬ (σ p ∈ J ∧ occ σ A (σ p) = K + 2 ∧
        p = lastOcc σ A (σ p))) ⊆ A :=
      Finset.filter_subset _ _
    have hmemA₀ : ∀ p, p ∈ A.filter (fun p => ¬ (σ p ∈ J ∧ occ σ A (σ p) = K + 2 ∧
        p = lastOcc σ A (σ p))) ↔
        p ∈ A ∧ ¬ (σ p ∈ J ∧ occ σ A (σ p) = K + 2 ∧ p = lastOcc σ A (σ p)) :=
      fun p => Finset.mem_filter
    generalize A.filter (fun p => ¬ (σ p ∈ J ∧ occ σ A (σ p) = K + 2 ∧
        p = lastOcc σ A (σ p))) = A₀ at hsub hmemA₀
    have hocc₀ : ∀ x ∈ J, 1 ≤ occ σ A₀ x ∧ occ σ A₀ x ≤ K + 1 := by
      intro x hx
      obtain ⟨h1, h2⟩ := hJ x hx
      by_cases hfull : occ σ A x = K + 2
      · have h3 : A₀.filter (fun p => σ p = x) =
            (A.filter (fun p => σ p = x)).erase (lastOcc σ A x) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_erase, hmemA₀]
          constructor
          · rintro ⟨⟨hpA, hcond⟩, hpx⟩
            subst hpx
            exact ⟨fun heq => hcond ⟨hx, hfull, heq⟩, hpA, rfl⟩
          · rintro ⟨hne, hpA, hpx⟩
            subst hpx
            exact ⟨⟨hpA, fun h => hne h.2.2⟩, rfl⟩
        have h4 : lastOcc σ A x ∈ A.filter (fun p => σ p = x) := by
          simp [lastOcc_spec h1]
        unfold occ
        rw [h3, Finset.card_erase_of_mem h4]
        unfold occ at hfull
        omega
      · have h3 : A₀.filter (fun p => σ p = x) = A.filter (fun p => σ p = x) := by
          ext p
          simp only [Finset.mem_filter, hmemA₀]
          constructor
          · rintro ⟨⟨hpA, _⟩, hpx⟩; exact ⟨hpA, hpx⟩
          · rintro ⟨hpA, hpx⟩; subst hpx; exact ⟨⟨hpA, fun h => hfull h.2.1⟩, rfl⟩
        unfold occ
        rw [h3]
        unfold occ at h1 h2 hfull
        omega
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_4
    obtain ⟨L', e', j, c, dir, he', heJ, hcard, hj1, hjK, hc0, hcj, hcmono, hmono, hlastseg⟩ :=
      ih σ A₀ R J (fun p hp => hA p (hsub hp)) hocc₀
    choose z hz using hlastseg
    have hyspec : ∀ a, lastOcc σ A (e' a) ∈ A ∧ σ (lastOcc σ A (e' a)) = e' a :=
      fun a => lastOcc_spec (hJ _ (heJ a)).1
    have hlast' : ∀ p ∈ A, ∀ a, σ p = e' a → p ≤ lastOcc σ A (e' a) :=
      fun p hp a ha => le_lastOcc hp ha
    have hA' : ∀ p ∈ A, ∀ a, σ p = e' a → p ∈ A₀ ∨ p = lastOcc σ A (e' a) := by
      intro p hp a ha
      by_cases h : p ∈ A₀
      · exact Or.inl h
      · right
        rw [hmemA₀] at h
        push Not at h
        have := (h hp).2.2
        rw [this, ha]
    obtain ⟨y, hydef⟩ : ∃ y : Fin L' → ℕ, ∀ a, y a = lastOcc σ A (e' a) := ⟨_, fun _ => rfl⟩
    simp only [← hydef] at hyspec hlast' hA'
    have hzy : ∀ a, z a ≤ y a := fun a => hlast' _ (hsub (hz a).1) a (hz a).2.2
    have hjj : j - 1 + 1 = j := by omega
    have hcm := cuts_mono hcmono
    have hlo_le : c (j - 1) ≤ R := by rw [← hcj]; exact hcm _ _ (by omega) le_rfl
    have hearly : ∀ i < j - 1, Mono σ A e' (dir i) (c i) (c (i + 1)) := by
      intro i hi p p' h1 h2 h3 h4 h5 a b ha hb
      have hci : c (i + 1) ≤ c (j - 1) := hcm _ _ (by omega) (by omega)
      have hp : p ∈ A₀ := by
        rcases hA' p h4 a ha with h | h
        · exact h
        · have := (hz a).2.1
          have := hzy a
          omega
      have hp' : p' ∈ A₀ := by
        rcases hA' p' h5 b hb with h | h
        · exact h
        · have := (hz b).2.1
          have := hzy b
          omega
      exact hmono i (by omega) p p' h1 h2 h3 hp hp' a b ha hb
    have hlastmono : Mono σ A₀ e' (dir (j - 1)) (c (j - 1)) R := by
      have := hmono (j - 1) (by omega)
      rwa [hjj, hcj] at this
    have key : ∃ (L : ℕ) (g : Fin L → Fin L') (mid : ℕ) (u₁ u₂ : Bool), StrictMono g ∧
        L' + 1 ≤ (L + 1) ^ 3 ∧ c (j - 1) ≤ mid ∧ mid ≤ R ∧
        Mono σ A (e' ∘ g) u₁ (c (j - 1)) mid ∧ Mono σ A (e' ∘ g) u₂ mid R ∧
        ∀ a, mid ≤ y (g a) := by
      cases hd : dir (j - 1) with
      | true =>
        rw [hd] at hlastmono
        exact extend_last σ A₀ A e' (c (j - 1)) R hlo_le he' hlastmono y z
          (fun a => ⟨(hz a).1, (hz a).2.1, hA _ (hsub (hz a).1), (hz a).2.2⟩)
          (fun a => ⟨(hyspec a).1, hA _ (hyspec a).1, (hyspec a).2⟩)
          (fun p hp _ _ a ha => hA' p hp a ha) (fun p hp _ _ a ha => hlast' p hp a ha) hsub
      | false =>
        rw [hd] at hlastmono
        have hrev : Mono σ A₀ (e' ∘ Fin.rev) true (c (j - 1)) R := by
          have h0 : Mono σ A₀ ((e' ∘ Fin.rev) ∘ Fin.rev) false (c (j - 1)) R := by
            have : (e' ∘ Fin.rev) ∘ Fin.rev = e' := by funext a; simp
            rw [this]; exact hlastmono
          simpa using h0.of_rev
        obtain ⟨L, g, mid, u₁, u₂, hg, hb, h1, h2, hm1, hm2, hyg⟩ :=
          extend_last σ A₀ A (e' ∘ Fin.rev) (c (j - 1)) R hlo_le (he'.comp Fin.rev_injective)
            hrev (y ∘ Fin.rev) (z ∘ Fin.rev)
            (fun a => ⟨(hz (Fin.rev a)).1, (hz (Fin.rev a)).2.1, hA _ (hsub (hz (Fin.rev a)).1),
              (hz (Fin.rev a)).2.2⟩)
            (fun a => ⟨(hyspec (Fin.rev a)).1, hA _ (hyspec (Fin.rev a)).1,
              (hyspec (Fin.rev a)).2⟩)
            (fun p hp _ _ a ha => hA' p hp (Fin.rev a) ha)
            (fun p hp _ _ a ha => hlast' p hp (Fin.rev a) ha) hsub
        have hcomp : (e' ∘ Fin.rev) ∘ g = (e' ∘ fun a => Fin.rev (g (Fin.rev a))) ∘ Fin.rev := by
          funext a; simp
        rw [hcomp] at hm1 hm2
        refine ⟨L, fun a => Fin.rev (g (Fin.rev a)), mid, !u₁, !u₂, ?_, hb, h1, h2, hm1.of_rev,
          hm2.of_rev, ?_⟩
        · intro a b hab
          exact Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
        · intro a
          exact hyg (Fin.rev a)
    obtain ⟨L, g, mid, u₁, u₂, hg, hb, h1, h2, hm1, hm2, hyg⟩ := key
    obtain ⟨c', hc'lt, hc'j, hc'j1⟩ : ∃ c' : ℕ → ℕ, (∀ i, i < j → c' i = c i) ∧ c' j = mid ∧
        c' (j + 1) = R :=
      ⟨fun i => if i < j then c i else if i = j then mid else R, fun i h => by simp [h], by simp,
        by simp⟩
    obtain ⟨dir', hd'lt, hd'j, hd'j1⟩ : ∃ dir' : ℕ → Bool, (∀ i, i < j - 1 → dir' i = dir i) ∧
        dir' (j - 1) = u₁ ∧ dir' j = u₂ := by
      refine ⟨fun i => if i < j - 1 then dir i else if i = j - 1 then u₁ else u₂,
        fun i h => by simp [h], by simp, ?_⟩
      have e1 : ¬ j < j - 1 := by omega
      have e2 : j ≠ j - 1 := by omega
      simp [e1, e2]
    refine ⟨L, e' ∘ g, j + 1, c', dir', he'.comp hg.injective, fun a => heJ _, ?_, by omega,
      by omega, ?_, hc'j1, ?_, ?_, ?_⟩
    · calc J.card + 1 ≤ (L' + 1) ^ (3 ^ K) := hcard
        _ ≤ ((L + 1) ^ 3) ^ (3 ^ K) := Nat.pow_le_pow_left hb _
        _ = (L + 1) ^ (3 ^ (K + 1)) := by rw [← pow_mul, pow_succ, mul_comm]
    · rw [hc'lt 0 (by omega)]; exact hc0
    · intro i hi
      rcases (by omega : i + 1 < j ∨ i + 1 = j ∨ i = j) with h | h | h
      · rw [hc'lt i (by omega), hc'lt (i + 1) h]
        exact hcmono i (by omega)
      · have hi' : i = j - 1 := by omega
        rw [hc'lt i (by omega), h, hc'j, hi']
        exact h1
      · rw [h, hc'j, hc'j1]
        exact h2
    · intro i hi
      rcases (by omega : i + 1 < j ∨ i + 1 = j ∨ i = j) with h | h | h
      · rw [hc'lt i (by omega), hc'lt (i + 1) h, hd'lt i (by omega)]
        exact (hearly i (by omega)).comp g hg
      · have hi' : i = j - 1 := by omega
        rw [hc'lt i (by omega), h, hc'j, hi', hd'j]
        exact hm1
      · rw [h, hc'j, hc'j1, hd'j1]
        exact hm2
    · intro a
      refine ⟨y (g a), (hyspec _).1, ?_, (hyspec _).2⟩
      rw [Nat.add_sub_cancel, hc'j]
      exact hyg a

/-- The sweeping lemma (Cai–Lipton; Barrington–Straubing Lemma 4.1) in the form used here: if
every point of `J` is read at most `K` times among the positions `0, …, R - 1`, there are
`L` points of `J`, with `|J| < 2 (L + 1) ^ (3 ^ (K - 1))`, whose reads split into at most `K`
consecutive runs, each weakly monotone in the index of the point. -/
theorem sweep_lemma (K : ℕ) (hK : 1 ≤ K) (σ : ℕ → ι) (R : ℕ) (J : Finset ι)
    (hJ : ∀ x ∈ J, occ σ (range R) x ≤ K) :
    ∃ (L : ℕ) (e : Fin L → ι) (j : ℕ) (c : ℕ → ℕ) (dir : ℕ → Bool),
      Function.Injective e ∧ (∀ a, e a ∈ J) ∧ J.card < 2 * (L + 1) ^ (3 ^ (K - 1)) ∧
      1 ≤ j ∧ j ≤ K ∧ c 0 = 0 ∧ c j = R ∧ (∀ i < j, c i ≤ c (i + 1)) ∧
      (∀ i < j, Mono σ (range R) e (dir i) (c i) (c (i + 1))) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := J)
    (fun x => occ σ (range R) x = 0)
  by_cases hbig : (J.filter (fun x => ¬ occ σ (range R) x = 0)).card ≤
      (J.filter (fun x => occ σ (range R) x = 0)).card
  · have hmem : ∀ a : Fin (J.filter (fun x => occ σ (range R) x = 0)).card,
        (((J.filter (fun x => occ σ (range R) x = 0)).equivFin.symm a : _) : ι) ∈
          J.filter (fun x => occ σ (range R) x = 0) := fun a => Subtype.coe_prop _
    refine ⟨_, fun a => ((J.filter (fun x => occ σ (range R) x = 0)).equivFin.symm a : _), 1,
      fun i => if i = 0 then 0 else R, fun _ => true, ?_, ?_, ?_, le_rfl, hK, by simp, by simp,
      ?_, ?_⟩
    · intro a b hab
      exact (Equiv.injective _) (Subtype.val_injective hab)
    · intro a
      exact (Finset.mem_filter.mp (hmem a)).1
    · have h4 : 3 ^ (K - 1) ≠ 0 := by positivity
      have := Nat.le_self_pow h4 ((J.filter (fun x => occ σ (range R) x = 0)).card + 1)
      omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp
    · intro i hi p p' h1 h2 h3 h4 h5 a b ha hb
      exfalso
      have h0 := (Finset.mem_filter.mp (hmem a)).2
      unfold occ at h0
      rw [Finset.card_eq_zero] at h0
      exact (Finset.eq_empty_iff_forall_notMem.mp h0) p (Finset.mem_filter.mpr ⟨h4, ha⟩)
  · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨L, e, j, c, dir, he, heJ, hcard, hj1, hjK, hc0, hcj, hcmono, hmono, -⟩ :=
      sweep_core K' σ (range R) R (J.filter (fun x => ¬ occ σ (range R) x = 0))
        (fun p hp => Finset.mem_range.mp hp)
        (fun x hx => ⟨by have := (Finset.mem_filter.mp hx).2; omega,
          hJ x (Finset.mem_filter.mp hx).1⟩)
    refine ⟨L, e, j, c, dir, he, fun a => (Finset.mem_filter.mp (heJ a)).1, ?_, hj1, hjK, hc0,
      hcj, hcmono, hmono⟩
    rw [Nat.add_sub_cancel]
    omega

end Sweep

/-! ### Programs over a monoid -/

section Programs

variable {S : Type*} [Monoid S] {ι : Type*}

/-- The value of a program, given as the list of its instructions `(i, f)`, on the input `X`:
the product of the `f (X i)` in order. -/
def progVal (P : List (ι × (Bool → S))) (X : ι → Bool) : S :=
  (P.map (fun ins => ins.2 (X ins.1))).prod

/-- The ordered product of `f p` over the positions `lo ≤ p < hi`. -/
def iprod (f : ℕ → S) (lo hi : ℕ) : S := ((List.Ico lo hi).map f).prod

private theorem wm__gh_jkivilin_13ca31c7_4 : True := trivial

theorem iprod_append (f : ℕ → S) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    iprod f a b * iprod f b c = iprod f a c := by
  unfold iprod
  rw [← List.prod_append, ← List.map_append, List.Ico.append_consecutive h1 h2]

theorem iprod_congr {f g : ℕ → S} {lo hi : ℕ} (h : ∀ p, lo ≤ p → p < hi → f p = g p) :
    iprod f lo hi = iprod g lo hi := by
  unfold iprod
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [List.Ico.mem] at hp
  exact h p hp.1 hp.2

theorem iprod_self (f : ℕ → S) (a : ℕ) : iprod f a a = 1 := by simp [iprod]

theorem iprod_telescope (f : ℕ → S) (d : ℕ → ℕ) (r : ℕ) (hd : ∀ k < r, d k ≤ d (k + 1)) :
    iprod f (d 0) (d r) = ((List.range r).map (fun k => iprod f (d k) (d (k + 1)))).prod := by
  induction r with
  | zero => simp [iprod_self]
  | succ r ih =>
    have hm : d 0 ≤ d r := cuts_mono (fun i hi => hd i (by omega)) 0 r (Nat.zero_le _) le_rfl
    rw [List.range_succ, List.map_append, List.prod_append, ← ih (fun k hk => hd k (by omega))]
    simp [iprod_append f hm (hd r (by omega))]

theorem iprod_telescope_rev (f : ℕ → S) (d : ℕ → ℕ) (r : ℕ) (hd : ∀ k < r, d (k + 1) ≤ d k) :
    iprod f (d r) (d 0) =
      ((List.range r).reverse.map (fun k => iprod f (d (k + 1)) (d k))).prod := by
  induction r with
  | zero => simp [iprod_self]
  | succ r ih =>
    have hm : ∀ k, k ≤ r → d k ≤ d 0 := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ihk => intro hk; exact (hd k (by omega)).trans (ihk (by omega))
    rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append,
      ← ih (fun k hk => hd k (by omega))]
    simp [iprod_append f (hd r (by omega)) (hm r le_rfl)]

variable [Inhabited ι]

/-- The input position read by the instruction at position `p` of the program. -/
def rd (P : List (ι × (Bool → S))) (p : ℕ) : ι := (P.getD p (default, fun _ => 1)).1

/-- The monoid element emitted by the instruction at position `p` on the input `X`. -/
def emit (P : List (ι × (Bool → S))) (X : ι → Bool) (p : ℕ) : S :=
  (P.getD p (default, fun _ => 1)).2 (X (rd P p))

theorem progVal_eq_iprod (P : List (ι × (Bool → S))) (X : ι → Bool) :
    progVal P X = iprod (emit P X) 0 P.length := by
  unfold progVal iprod
  rw [List.Ico.zero_bot]
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P a ih =>
    rw [List.map_append, List.prod_append, ih, List.length_append, List.length_singleton,
      List.range_succ, List.map_append, List.prod_append]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro p hp
      have hp' : p < P.length := List.mem_range.mp hp
      have e2 : (P ++ [a])[p]? = P[p]? := List.getElem?_append_left hp'
      simp [emit, rd, e2, hp']
    · simp [emit, rd]

/-! ### Step 3: blocks on a sweeping program -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_5

open Classical in
/-- The truth table with a one at the point `e a` exactly when the cell `a / l` is switched on by
`cells` and the content bit `h (a / l) (a % l)` is set; zero outside the points `e a`. -/
noncomputable def tab {L : ℕ} (e : Fin L → ι) (l : ℕ) (cells : ℕ → Bool) (h : ℕ → ℕ → Bool) :
    ι → Bool :=
  fun x => decide (∃ a : Fin L, e a = x ∧ cells (a.val / l) = true ∧
    h (a.val / l) (a.val % l) = true)

omit [Inhabited ι] in
theorem tab_true_iff {L : ℕ} (e : Fin L → ι) (l : ℕ) (cells : ℕ → Bool) (h : ℕ → ℕ → Bool)
    (x : ι) : tab e l cells h x = true ↔ ∃ a : Fin L, e a = x ∧ cells (a.val / l) = true ∧
      h (a.val / l) (a.val % l) = true := by
  simp only [tab, decide_eq_true_eq]

omit [Inhabited ι] in
theorem tab_apply {L : ℕ} {e : Fin L → ι} (he : Function.Injective e) (l : ℕ)
    (cells : ℕ → Bool) (h : ℕ → ℕ → Bool) (a : Fin L) :
    tab e l cells h (e a) = (cells (a.val / l) && h (a.val / l) (a.val % l)) := by
  unfold tab
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨a', ha', h1, h2⟩
    have := he ha'
    subst this
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, rfl, h1, h2⟩

omit [Inhabited ι] in
theorem tab_eq_false {L : ℕ} {e : Fin L → ι} (l : ℕ) (cells : ℕ → Bool) (h : ℕ → ℕ → Bool)
    {x : ι} (hx : ∀ a, e a ≠ x) : tab e l cells h x = false := by
  unfold tab
  rw [decide_eq_false_iff_not]
  rintro ⟨a, ha, -⟩
  exact hx a ha

private theorem wm__gh_jkivilin_13ca31c7_5 : True := trivial

theorem emit_tab_congr (P : List (ι × (Bool → S))) {L : ℕ} {e : Fin L → ι}
    (he : Function.Injective e) (l : ℕ) (h : ℕ → ℕ → Bool) {cells cells' : ℕ → Bool} (p : ℕ)
    (hc : ∀ a : Fin L, rd P p = e a → cells (a.val / l) = cells' (a.val / l)) :
    emit P (tab e l cells h) p = emit P (tab e l cells' h) p := by
  unfold emit
  by_cases hx : ∃ a, e a = rd P p
  · obtain ⟨a, ha⟩ := hx
    rw [← ha, tab_apply he, tab_apply he, hc a ha.symm]
  · push Not at hx
    rw [tab_eq_false _ _ _ hx, tab_eq_false _ _ _ hx]

open Classical in
/-- The first position in `[lo, hi)` satisfying `Q`, or `hi` if there is none. -/
noncomputable def cut (Q : ℕ → Prop) (lo hi : ℕ) : ℕ :=
  if h : ∃ p, lo ≤ p ∧ p < hi ∧ Q p then Nat.find h else hi

theorem cut_bounds (Q : ℕ → Prop) {lo hi : ℕ} (hlohi : lo ≤ hi) :
    lo ≤ cut Q lo hi ∧ cut Q lo hi ≤ hi := by
  classical
  by_cases h : ∃ p, lo ≤ p ∧ p < hi ∧ Q p
  · have e : cut Q lo hi = Nat.find h := by simp only [cut, h, ↓reduceDIte]
    have := Nat.find_spec h
    omega
  · have e : cut Q lo hi = hi := by simp only [cut, h, ↓reduceDIte]
    omega

theorem cut_not (Q : ℕ → Prop) {lo hi p : ℕ} (h1 : lo ≤ p) (h2 : p < cut Q lo hi) : ¬ Q p := by
  classical
  by_cases h : ∃ p, lo ≤ p ∧ p < hi ∧ Q p
  · have e : cut Q lo hi = Nat.find h := by simp only [cut, h, ↓reduceDIte]
    have hs := Nat.find_spec h
    intro hq
    rw [e] at h2
    exact Nat.find_min h h2 ⟨h1, by omega, hq⟩
  · have e : cut Q lo hi = hi := by simp only [cut, h, ↓reduceDIte]
    intro hq
    exact h ⟨p, h1, by omega, hq⟩

theorem cut_spec (Q : ℕ → Prop) {lo hi : ℕ} (h : cut Q lo hi < hi) : Q (cut Q lo hi) := by
  classical
  by_cases hh : ∃ p, lo ≤ p ∧ p < hi ∧ Q p
  · have e : cut Q lo hi = Nat.find hh := by simp only [cut, hh, ↓reduceDIte]
    rw [e]
    exact (Nat.find_spec hh).2.2
  · have e : cut Q lo hi = hi := by simp only [cut, hh, ↓reduceDIte]
    omega

/-- Position `p` reads a point `e a` of index at least `θ`. -/
def QU (P : List (ι × (Bool → S))) {L : ℕ} (e : Fin L → ι) (θ : ℕ) (p : ℕ) : Prop :=
  ∃ a : Fin L, rd P p = e a ∧ θ ≤ a.val

/-- Position `p` reads a point `e a` of index below `θ`. -/
def QD (P : List (ι × (Bool → S))) {L : ℕ} (e : Fin L → ι) (θ : ℕ) (p : ℕ) : Prop :=
  ∃ a : Fin L, rd P p = e a ∧ a.val < θ

section Cuts

variable {P : List (ι × (Bool → S))} {L : ℕ} {e : Fin L → ι} {R lo hi : ℕ}

theorem cutU_lt {θ p : ℕ} {a : Fin L} (h1 : lo ≤ p) (h2 : p < cut (QU P e θ) lo hi)
    (ha : rd P p = e a) : a.val < θ := by
  by_contra hcon
  exact cut_not _ h1 h2 ⟨a, ha, not_lt.mp hcon⟩

theorem cutU_ge (hm : Mono (rd P) (range R) e true lo hi) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (he : Function.Injective e) {θ p : ℕ} {a : Fin L} (h1 : cut (QU P e θ) lo hi ≤ p)
    (h2 : p < hi) (ha : rd P p = e a) : θ ≤ a.val := by
  have hlt : cut (QU P e θ) lo hi < hi := by omega
  obtain ⟨a₀, ha₀, hθ⟩ := cut_spec _ hlt
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h] at ha
    have := he (ha₀.symm.trans ha)
    rw [← this]
    exact hθ
  · have hlo := (cut_bounds (QU P e θ) hlohi).1
    have := hm _ p hlo h h2 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) a₀ a ha₀ ha
    simp only [ite_true] at this
    exact hθ.trans this

theorem cutU_mono (hlohi : lo ≤ hi) {θ θ' : ℕ} (h : θ ≤ θ') :
    cut (QU P e θ) lo hi ≤ cut (QU P e θ') lo hi := by
  by_contra hcon
  push Not at hcon
  have hb := cut_bounds (QU P e θ) hlohi
  have hb' := cut_bounds (QU P e θ') hlohi
  have hlt : cut (QU P e θ') lo hi < hi := by omega
  obtain ⟨a, ha, hθ⟩ := cut_spec _ hlt
  exact cut_not (QU P e θ) hb'.1 hcon ⟨a, ha, h.trans hθ⟩

theorem cutD_ge {θ p : ℕ} {a : Fin L} (h1 : lo ≤ p) (h2 : p < cut (QD P e θ) lo hi)
    (ha : rd P p = e a) : θ ≤ a.val := by
  by_contra hcon
  exact cut_not _ h1 h2 ⟨a, ha, not_le.mp hcon⟩

theorem cutD_lt (hm : Mono (rd P) (range R) e false lo hi) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (he : Function.Injective e) {θ p : ℕ} {a : Fin L} (h1 : cut (QD P e θ) lo hi ≤ p)
    (h2 : p < hi) (ha : rd P p = e a) : a.val < θ := by
  have hlt : cut (QD P e θ) lo hi < hi := by omega
  obtain ⟨a₀, ha₀, hθ⟩ := cut_spec _ hlt
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h] at ha
    have := he (ha₀.symm.trans ha)
    rw [← this]
    exact hθ
  · have hlo := (cut_bounds (QD P e θ) hlohi).1
    have := hm _ p hlo h h2 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) a₀ a ha₀ ha
    simp only [Bool.false_eq_true, ite_false] at this
    exact lt_of_le_of_lt this hθ

theorem cutD_anti (hlohi : lo ≤ hi) {θ θ' : ℕ} (h : θ ≤ θ') :
    cut (QD P e θ') lo hi ≤ cut (QD P e θ) lo hi := by
  by_contra hcon
  push Not at hcon
  have hb := cut_bounds (QD P e θ) hlohi
  have hb' := cut_bounds (QD P e θ') hlohi
  have hlt : cut (QD P e θ) lo hi < hi := by omega
  obtain ⟨a, ha, hθ⟩ := cut_spec _ hlt
  exact cut_not (QD P e θ') hb.1 hcon ⟨a, ha, lt_of_lt_of_le hθ h⟩

end Cuts

open Classical in
/-- The cells switched on by a chain `g 0 < g 1 < ⋯` and a word `w`: the cell `g k` for each `k < r`
with `w k = 1`. -/
noncomputable def cellsOf (g : ℕ → ℕ) (r : ℕ) (w : ℕ → Bool) (c : ℕ) : Bool :=
  decide (∃ k, k < r ∧ w k = true ∧ g k = c)

theorem cellsOf_true_iff (g : ℕ → ℕ) (r : ℕ) (w : ℕ → Bool) (c : ℕ) :
    cellsOf g r w c = true ↔ ∃ k, k < r ∧ w k = true ∧ g k = c := by
  simp only [cellsOf, decide_eq_true_eq]

theorem chain_lt {g : ℕ → ℕ} {r : ℕ} (hg : ∀ k < r, g k < g (k + 1)) :
    ∀ k k', k < k' → k' ≤ r → g k < g k' := by
  intro k k' hkk'
  induction k', hkk' using Nat.le_induction with
  | base => intro h; exact hg k (by omega)
  | succ k' hk' ih => intro h; exact (ih (by omega)).trans (hg k' (by omega))

theorem chain_le {g : ℕ → ℕ} {r : ℕ} (hg : ∀ k < r, g k < g (k + 1)) (k k' : ℕ) (h1 : k ≤ k')
    (h2 : k' ≤ r) : g k ≤ g k' := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]
  · exact (chain_lt hg k k' h h2).le

theorem cells_lt {g : ℕ → ℕ} {r : ℕ} (hg : ∀ k < r, g k < g (k + 1)) (w : ℕ → Bool) {c : ℕ}
    (h : c < g 0) : cellsOf g r w c = false := by
  unfold cellsOf
  rw [decide_eq_false_iff_not]
  rintro ⟨k, hk, -, hgk⟩
  have := chain_le hg 0 k (Nat.zero_le _) hk.le
  omega

theorem cells_ge {g : ℕ → ℕ} {r : ℕ} (hg : ∀ k < r, g k < g (k + 1)) (w : ℕ → Bool) {c : ℕ}
    (h : g r ≤ c) : cellsOf g r w c = false := by
  unfold cellsOf
  rw [decide_eq_false_iff_not]
  rintro ⟨k, hk, -, hgk⟩
  have := chain_lt hg k r hk le_rfl
  omega

theorem cells_mid {g : ℕ → ℕ} {r : ℕ} (hg : ∀ k < r, g k < g (k + 1)) (w : ℕ → Bool) {c k : ℕ}
    (hk : k < r) (h1 : g k ≤ c) (h2 : c < g (k + 1)) :
    cellsOf g r w c = (w k && decide (c = g k)) := by
  unfold cellsOf
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨k', hk', hw, hgk⟩
    have hkk : k' = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := chain_lt hg k' k h hk.le
        omega
      · have := chain_le hg (k + 1) k' h hk'.le
        omega
    subst hkk
    exact ⟨hw, hgk.symm⟩
  · rintro ⟨hw, hc⟩
    exact ⟨k, hk, hw, hc.symm⟩

/-- The value emitted in one run `[lo, hi)` while reading the segment between the grid points `g`
and `g'`, when that segment holds the block of the letter `b`: the colour of the pair `(g, g')`. -/
noncomputable def segVal (P : List (ι × (Bool → S))) {L : ℕ} (e : Fin L → ι) (l : ℕ)
    (h : ℕ → ℕ → Bool) (up : Bool) (lo hi : ℕ) (g g' : ℕ) (b : Bool) : S :=
  if up then iprod (emit P (tab e l (fun c => b && decide (c = g)) h))
      (cut (QU P e (g * l)) lo hi) (cut (QU P e (g' * l)) lo hi)
  else iprod (emit P (tab e l (fun c => b && decide (c = g)) h))
      (cut (QD P e (g' * l)) lo hi) (cut (QD P e (g * l)) lo hi)

section SweepValue

variable {P : List (ι × (Bool → S))} {L : ℕ} {e : Fin L → ι} {R lo hi : ℕ}

theorem sweep_value_up (hm : Mono (rd P) (range R) e true lo hi) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (he : Function.Injective e) {l : ℕ} (hl : 0 < l) {g : ℕ → ℕ} {r : ℕ}
    (hg : ∀ k < r, g k < g (k + 1)) (w : ℕ → Bool) (h : ℕ → ℕ → Bool) :
    iprod (emit P (tab e l (cellsOf g r w) h)) lo hi =
      iprod (emit P (tab e l (fun _ => false) h)) lo (cut (QU P e (g 0 * l)) lo hi) *
      ((List.range r).map (fun k => segVal P e l h true lo hi (g k) (g (k + 1)) (w k))).prod *
      iprod (emit P (tab e l (fun _ => false) h)) (cut (QU P e (g r * l)) lo hi) hi := by
  have hDmono : ∀ k < r, cut (QU P e (g k * l)) lo hi ≤ cut (QU P e (g (k + 1) * l)) lo hi :=
    fun k hk => cutU_mono hlohi (Nat.mul_le_mul_right l (hg k hk).le)
  have hD0 := cut_bounds (QU P e (g 0 * l)) hlohi
  have hDr := cut_bounds (QU P e (g r * l)) hlohi
  have hD0r : cut (QU P e (g 0 * l)) lo hi ≤ cut (QU P e (g r * l)) lo hi :=
    cuts_mono (c := fun k => cut (QU P e (g k * l)) lo hi) hDmono 0 r (Nat.zero_le _) le_rfl
  have e1 : iprod (emit P (tab e l (cellsOf g r w) h)) lo hi =
      iprod (emit P (tab e l (cellsOf g r w) h)) lo (cut (QU P e (g 0 * l)) lo hi) *
      iprod (emit P (tab e l (cellsOf g r w) h)) (cut (QU P e (g 0 * l)) lo hi)
        (cut (QU P e (g r * l)) lo hi) *
      iprod (emit P (tab e l (cellsOf g r w) h)) (cut (QU P e (g r * l)) lo hi) hi := by
    rw [iprod_append _ hD0.1 hD0r, iprod_append _ (hD0.1.trans hD0r) hDr.2]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_6
  rw [e1]
  congr 1
  · congr 1
    · apply iprod_congr
      intro p h1 h2
      apply emit_tab_congr P he
      intro a ha
      have := cutU_lt h1 h2 ha
      rw [cells_lt hg w ((Nat.div_lt_iff_lt_mul hl).mpr this)]
    · rw [iprod_telescope _ (fun k => cut (QU P e (g k * l)) lo hi) r hDmono]
      congr 1
      apply List.map_congr_left
      intro k hk
      have hk' := List.mem_range.mp hk
      simp only [segVal, ite_true]
      apply iprod_congr
      intro p h1 h2
      apply emit_tab_congr P he
      intro a ha
      have hlo_p : lo ≤ p := le_trans (cut_bounds _ hlohi).1 h1
      have hp_hi : p < hi := lt_of_lt_of_le h2 (cut_bounds _ hlohi).2
      have i1 := cutU_ge hm hlohi hR he h1 hp_hi ha
      have i2 := cutU_lt hlo_p h2 ha
      exact cells_mid hg w hk' ((Nat.le_div_iff_mul_le hl).mpr i1)
        ((Nat.div_lt_iff_lt_mul hl).mpr i2)
  · apply iprod_congr
    intro p h1 h2
    apply emit_tab_congr P he
    intro a ha
    have := cutU_ge hm hlohi hR he h1 h2 ha
    rw [cells_ge hg w ((Nat.le_div_iff_mul_le hl).mpr this)]

private theorem wm__gh_jkivilin_13ca31c7_6 : True := trivial

theorem sweep_value_down (hm : Mono (rd P) (range R) e false lo hi) (hlohi : lo ≤ hi)
    (hR : hi ≤ R) (he : Function.Injective e) {l : ℕ} (hl : 0 < l) {g : ℕ → ℕ} {r : ℕ}
    (hg : ∀ k < r, g k < g (k + 1)) (w : ℕ → Bool) (h : ℕ → ℕ → Bool) :
    iprod (emit P (tab e l (cellsOf g r w) h)) lo hi =
      iprod (emit P (tab e l (fun _ => false) h)) lo (cut (QD P e (g r * l)) lo hi) *
      ((List.range r).reverse.map
        (fun k => segVal P e l h false lo hi (g k) (g (k + 1)) (w k))).prod *
      iprod (emit P (tab e l (fun _ => false) h)) (cut (QD P e (g 0 * l)) lo hi) hi := by
  have hDanti : ∀ k < r, cut (QD P e (g (k + 1) * l)) lo hi ≤ cut (QD P e (g k * l)) lo hi :=
    fun k hk => cutD_anti hlohi (Nat.mul_le_mul_right l (hg k hk).le)
  have hD0 := cut_bounds (QD P e (g 0 * l)) hlohi
  have hDr := cut_bounds (QD P e (g r * l)) hlohi
  have hDr0 : cut (QD P e (g r * l)) lo hi ≤ cut (QD P e (g 0 * l)) lo hi := by
    have : ∀ k, k ≤ r → cut (QD P e (g k * l)) lo hi ≤ cut (QD P e (g 0 * l)) lo hi := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ihk => intro hk; exact (hDanti k (by omega)).trans (ihk (by omega))
    exact this r le_rfl
  have e1 : iprod (emit P (tab e l (cellsOf g r w) h)) lo hi =
      iprod (emit P (tab e l (cellsOf g r w) h)) lo (cut (QD P e (g r * l)) lo hi) *
      iprod (emit P (tab e l (cellsOf g r w) h)) (cut (QD P e (g r * l)) lo hi)
        (cut (QD P e (g 0 * l)) lo hi) *
      iprod (emit P (tab e l (cellsOf g r w) h)) (cut (QD P e (g 0 * l)) lo hi) hi := by
    rw [iprod_append _ hDr.1 hDr0, iprod_append _ (hDr.1.trans hDr0) hD0.2]
  rw [e1]
  congr 1
  · congr 1
    · apply iprod_congr
      intro p h1 h2
      apply emit_tab_congr P he
      intro a ha
      have := cutD_ge h1 h2 ha
      rw [cells_ge hg w ((Nat.le_div_iff_mul_le hl).mpr this)]
    · rw [iprod_telescope_rev _ (fun k => cut (QD P e (g k * l)) lo hi) r hDanti]
      congr 1
      apply List.map_congr_left
      intro k hk
      have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
      simp only [segVal, Bool.false_eq_true, ite_false]
      apply iprod_congr
      intro p h1 h2
      apply emit_tab_congr P he
      intro a ha
      have hlo_p : lo ≤ p := le_trans (cut_bounds _ hlohi).1 h1
      have hp_hi : p < hi := lt_of_lt_of_le h2 (cut_bounds _ hlohi).2
      have i1 := cutD_lt hm hlohi hR he h1 hp_hi ha
      have i2 := cutD_ge hlo_p h2 ha
      exact cells_mid hg w hk' ((Nat.le_div_iff_mul_le hl).mpr i2)
        ((Nat.div_lt_iff_lt_mul hl).mpr i1)
  · apply iprod_congr
    intro p h1 h2
    apply emit_tab_congr P he
    intro a ha
    have := cutD_lt hm hlohi hR he h1 h2 ha
    rw [cells_lt hg w ((Nat.div_lt_iff_lt_mul hl).mpr this)]

end SweepValue

end Programs

/-! ### Steps 3 and 4 together: the two words give the same value -/

section SameValue

variable {S : Type*} [Monoid S] {ι : Type*} [Inhabited ι]

theorem range_map_decide (a b : ℕ) :
    (List.range (a + b)).map (fun k => decide (k < a)) =
      List.replicate a true ++ List.replicate b false := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp [hk]
  · rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp

/-- The word `1^(t+mq) 0^t` as a sequence. -/
def wU (t m q : ℕ) : ℕ → Bool := fun k => decide (k < t + m * q)

/-- The word `1^t 0^(t+mq)` as a sequence. -/
def wV (t : ℕ) : ℕ → Bool := fun k => decide (k < t)

theorem range_map_wU (t m q : ℕ) : (List.range (2 * t + m * q)).map (wU t m q) = wordU t m q := by
  have : 2 * t + m * q = (t + m * q) + t := by ring
  rw [this]
  exact range_map_decide _ _

theorem range_map_wV (t m q : ℕ) : (List.range (2 * t + m * q)).map (wV t) = wordV t m q := by
  have : 2 * t + m * q = t + (t + m * q) := by ring
  rw [this]
  exact range_map_decide _ _

variable {P : List (ι × (Bool → S))} {L : ℕ} {e : Fin L → ι}

/-- In one monotone run, on a chain all of whose pairs have the same colour, the program emits the
same value on the inputs built from the two words. -/
theorem sweep_same {R lo hi : ℕ} (up : Bool) (hm : Mono (rd P) (range R) e up lo hi)
    (hlohi : lo ≤ hi) (hR : hi ≤ R) (he : Function.Injective e) {l : ℕ} (hl : 0 < l) {t q : ℕ}
    (hS : ∀ x : S, x ^ (t + q) = x ^ t) (m : ℕ) {g : ℕ → ℕ}
    (hg : ∀ k < 2 * t + m * q, g k < g (k + 1)) (h : ℕ → ℕ → Bool) (φ : Bool → S)
    (hφ : ∀ k < 2 * t + m * q, ∀ b, segVal P e l h up lo hi (g k) (g (k + 1)) b = φ b) :
    iprod (emit P (tab e l (cellsOf g (2 * t + m * q) (wU t m q)) h)) lo hi =
      iprod (emit P (tab e l (cellsOf g (2 * t + m * q) (wV t)) h)) lo hi := by
  cases up with
  | true =>
    rw [sweep_value_up hm hlohi hR he hl hg, sweep_value_up hm hlohi hR he hl hg]
    congr 2
    have e1 : ∀ w : ℕ → Bool, (List.range (2 * t + m * q)).map
        (fun k => segVal P e l h true lo hi (g k) (g (k + 1)) (w k)) =
        ((List.range (2 * t + m * q)).map w).map φ := by
      intro w
      rw [List.map_map]
      apply List.map_congr_left
      intro k hk
      exact hφ k (List.mem_range.mp hk) (w k)
    rw [e1, e1, range_map_wU, range_map_wV, prod_map_wordU_eq hS]
  | false =>
    rw [sweep_value_down hm hlohi hR he hl hg, sweep_value_down hm hlohi hR he hl hg]
    congr 2
    have e1 : ∀ w : ℕ → Bool, (List.range (2 * t + m * q)).reverse.map
        (fun k => segVal P e l h false lo hi (g k) (g (k + 1)) (w k)) =
        ((List.range (2 * t + m * q)).map w).reverse.map φ := by
      intro w
      rw [← List.map_reverse, List.map_map]
      apply List.map_congr_left
      intro k hk
      exact hφ k (List.mem_range.mp (List.mem_reverse.mp hk)) (w k)
    rw [e1, e1, range_map_wU, range_map_wV, prod_map_reverse_wordU_eq hS]

/-- On a sweeping program and a chain that is monochromatic for every run, the program takes the
same value on the inputs built from `1^(t+mq) 0^t` and from `1^t 0^(t+mq)`. -/
theorem same_value (P : List (ι × (Bool → S))) {L : ℕ} (e : Fin L → ι)
    (he : Function.Injective e) (j : ℕ) (c : ℕ → ℕ) (dir : ℕ → Bool) (hc0 : c 0 = 0)
    (hcj : c j = P.length) (hcm : ∀ i < j, c i ≤ c (i + 1))
    (hmono : ∀ i < j, Mono (rd P) (range P.length) e (dir i) (c i) (c (i + 1))) {l : ℕ}
    (hl : 0 < l) {t q : ℕ} (hS : ∀ x : S, x ^ (t + q) = x ^ t) (m : ℕ) {g : ℕ → ℕ}
    (hg : ∀ k < 2 * t + m * q, g k < g (k + 1)) (h : ℕ → ℕ → Bool) (φ : ℕ → Bool → S)
    (hφ : ∀ i < j, ∀ k < 2 * t + m * q, ∀ b,
      segVal P e l h (dir i) (c i) (c (i + 1)) (g k) (g (k + 1)) b = φ i b) :
    progVal P (tab e l (cellsOf g (2 * t + m * q) (wU t m q)) h) =
      progVal P (tab e l (cellsOf g (2 * t + m * q) (wV t)) h) := by
  have e0 : ∀ X, progVal P X = iprod (emit P X) (c 0) (c j) := by
    intro X
    rw [progVal_eq_iprod, hc0, hcj]
  rw [e0, e0, iprod_telescope _ c j hcm, iprod_telescope _ c j hcm]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hR : c (i + 1) ≤ P.length := by
    rw [← hcj]
    exact cuts_mono hcm (i + 1) j (by omega) le_rfl
  exact sweep_same (dir i) (hmono i hi') (hcm i hi') hR he hl hS m hg h (φ i) (hφ i hi')

/-- A chain of grid points indexed by `Fin (r + 1)`, as a sequence of natural numbers. -/
def chainN {r n' : ℕ} (a : Fin (r + 1) → Fin n') (k : ℕ) : ℕ :=
  if hk : k < r + 1 then (a ⟨k, hk⟩).val else 0

theorem chainN_of_lt {r n' : ℕ} (a : Fin (r + 1) → Fin n') {k : ℕ} (hk : k < r + 1) :
    chainN a k = (a ⟨k, hk⟩).val := by
  simp [chainN, hk]

theorem chainN_lt {r n' : ℕ} {a : Fin (r + 1) → Fin n'} (ha : StrictMono a) :
    ∀ k < r, chainN a k < chainN a (k + 1) := by
  intro k hk
  rw [chainN_of_lt a (by omega : k < r + 1), chainN_of_lt a (by omega : k + 1 < r + 1)]
  exact ha (by simp [Fin.lt_def])

/-- Steps 3 and 4: with more than `r ^ (|S| ^ (2K))` grid points, `r = 2t + mq`, a program
with at most `K` monotone runs has a chain of grid points on which the two words give the same
value, whatever the block contents `h`. -/
theorem exists_chain_same [Fintype S] (P : List (ι × (Bool → S))) {L : ℕ} (e : Fin L → ι)
    (he : Function.Injective e) (j : ℕ) (c : ℕ → ℕ) (dir : ℕ → Bool) (hc0 : c 0 = 0)
    (hcj : c j = P.length) (hcm : ∀ i < j, c i ≤ c (i + 1))
    (hmono : ∀ i < j, Mono (rd P) (range P.length) e (dir i) (c i) (c (i + 1))) {K : ℕ}
    (hjK : j ≤ K) {l : ℕ} (hl : 0 < l) {t q : ℕ} (ht : 1 ≤ t)
    (hS : ∀ x : S, x ^ (t + q) = x ^ t) (m : ℕ) (h : ℕ → ℕ → Bool) {n' : ℕ}
    (hch : (2 * t + m * q) ^ (Fintype.card S ^ (K * 2)) < n') :
    ∃ a : Fin (2 * t + m * q + 1) → Fin n', StrictMono a ∧
      progVal P (tab e l (cellsOf (chainN a) (2 * t + m * q) (wU t m q)) h) =
        progVal P (tab e l (cellsOf (chainN a) (2 * t + m * q) (wV t)) h) := by
  obtain ⟨a, φ, ha, hφ⟩ := exists_mono_segments_of_le hjK
    (fun (s : Fin j) (x y : Fin n') (b : Bool) =>
      segVal P e l h (dir s) (c s) (c (s + 1)) x.val y.val b)
    (2 * t + m * q) (by omega) hch
  refine ⟨a, ha, same_value P e he j c dir hc0 hcj hcm hmono hl hS m (chainN_lt ha) h
    (fun i b => if hi : i < j then φ ⟨i, hi⟩ b else 1) ?_⟩
  intro i hi k hk b
  have := hφ ⟨i, hi⟩ ⟨k, hk⟩ b
  simp only [hi, ↓reduceDIte]
  rw [chainN_of_lt a (by omega : k < 2 * t + m * q + 1),
    chainN_of_lt a (by omega : k + 1 < 2 * t + m * q + 1)]
  exact this

end SameValue

/-! ### Circuit complexity and the sparse upper bound (Step 5a) -/

section Circuits

/-- A circuit is well formed if every gate reads only inputs and earlier gates. -/
def WellFormed {G n : ℕ} (code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n)) : Prop :=
  ∀ k : Fin G, (code k).2.1.val < n + k.val ∧ (code k).2.2.val < n + k.val

/-- Circuit complexity of a truth table on `n` variables: the least number of gates (AND and OR of
fan-in 2, NOT) of a well-formed circuit computing it. The output is the last gate (for a circuit
without gates, the last input). -/
noncomputable def complexity {n : ℕ} (X : (Fin n → Bool) → Bool) : ℕ :=
  sInf {G | ∃ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_7
    WellFormed code ∧ evalTable code = X}

/-- The value of a gate whose wire indices are natural numbers. -/
def gateValN (g : Fin 3 × ℕ × ℕ) (l : List Bool) : Bool :=
  if g.1 = 0 then l.getD g.2.1 false && l.getD g.2.2 false
  else if g.1 = 1 then l.getD g.2.1 false || l.getD g.2.2 false
  else !(l.getD g.2.1 false)

/-- Run a list of gates on a list of wires, appending one wire per gate. -/
def runG : List (Fin 3 × ℕ × ℕ) → List Bool → List Bool
  | [], w => w
  | g :: gs, w => runG gs (w ++ [gateValN g w])

private theorem wm__gh_jkivilin_13ca31c7_7 : True := trivial

theorem runG_append (gs gs' : List (Fin 3 × ℕ × ℕ)) (w : List Bool) :
    runG (gs ++ gs') w = runG gs' (runG gs w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp [runG, ih]

theorem runG_snoc (gs : List (Fin 3 × ℕ × ℕ)) (g : Fin 3 × ℕ × ℕ) (w : List Bool) :
    runG (gs ++ [g]) w = runG gs w ++ [gateValN g (runG gs w)] := by
  rw [runG_append]
  rfl

/-- A list of gates in which every gate reads earlier wires is a well-formed circuit. -/
theorem exists_code (n : ℕ) (gs : List (Fin 3 × ℕ × ℕ))
    (hwf : ∀ k (hk : k < gs.length), gs[k].2.1 < n + k ∧ gs[k].2.2 < n + k) :
    ∃ code : Fin gs.length → Fin 3 × Fin (gs.length + n) × Fin (gs.length + n),
      WellFormed code ∧ ∀ x : Fin n → Bool, wires code x gs.length = runG gs (List.ofFn x) := by
  refine ⟨fun k => (gs[k.val].1, ⟨gs[k.val].2.1, by have := hwf k.val k.isLt; omega⟩,
    ⟨gs[k.val].2.2, by have := hwf k.val k.isLt; omega⟩), fun k => hwf k.val k.isLt, ?_⟩
  intro x
  have key : ∀ k, k ≤ gs.length →
      wires (fun k : Fin gs.length => ((gs[k.val].1,
        ⟨gs[k.val].2.1, by have := hwf k.val k.isLt; omega⟩,
        ⟨gs[k.val].2.2, by have := hwf k.val k.isLt; omega⟩) :
          Fin 3 × Fin (gs.length + n) × Fin (gs.length + n))) x k =
        runG (gs.take k) (List.ofFn x) := by
    intro k
    induction k with
    | zero => intro _; simp [wires, runG]
    | succ k ih =>
      intro hk
      have hk' : k < gs.length := by omega
      rw [List.take_succ_eq_append_getElem hk', runG_snoc, ← ih (by omega)]
      simp only [wires, hk', ↓reduceDIte]
      rfl
  have := key gs.length le_rfl
  rwa [List.take_length] at this

/-- Wire lists that can be built gate by gate from the inputs: each new wire is the AND or OR of
two existing wires or the NOT of one. -/
inductive Builds (n : ℕ) : List ((Fin n → Bool) → Bool) → Prop
  | base : Builds n (List.ofFn (fun i x => x i))
  | and {ws : List ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool} :
      Builds n ws → f ∈ ws → g ∈ ws → Builds n (ws ++ [fun x => f x && g x])
  | or {ws : List ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool} :
      Builds n ws → f ∈ ws → g ∈ ws → Builds n (ws ++ [fun x => f x || g x])
  | not {ws : List ((Fin n → Bool) → Bool)} {f : (Fin n → Bool) → Bool} :
      Builds n ws → f ∈ ws → Builds n (ws ++ [fun x => !f x])

theorem gateValN_and (i i' : ℕ) (l : List Bool) :
    gateValN (0, i, i') l = (l.getD i false && l.getD i' false) := by simp [gateValN]

theorem gateValN_or (i i' : ℕ) (l : List Bool) :
    gateValN (1, i, i') l = (l.getD i false || l.getD i' false) := by simp [gateValN]

theorem gateValN_not (i i' : ℕ) (l : List Bool) :
    gateValN (2, i, i') l = !(l.getD i false) := by simp [gateValN]

theorem getD_map_apply {n : ℕ} (ws : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool) {i : ℕ}
    (hi : i < ws.length) : (ws.map (fun f => f x)).getD i false = ws[i] x := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem Builds.exists_gates {n : ℕ} {ws : List ((Fin n → Bool) → Bool)} (h : Builds n ws) :
    ∃ gs : List (Fin 3 × ℕ × ℕ), gs.length + n = ws.length ∧
      (∀ k (hk : k < gs.length), gs[k].2.1 < n + k ∧ gs[k].2.2 < n + k) ∧
      ∀ x : Fin n → Bool, runG gs (List.ofFn x) = ws.map (fun f => f x) := by
  induction h with
  | base =>
    refine ⟨[], by simp, fun k hk => absurd hk (by simp), ?_⟩
    intro x
    simp [runG, List.map_ofFn, Function.comp_def]
  | @and ws f g _ hf hg ih =>
    obtain ⟨gs, hlen, hwf, hrun⟩ := ih
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hg
    refine ⟨gs ++ [(0, i, i')], by simp; omega, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_or_ge k gs.length with h | h
      · rw [List.getElem_append_left h]
        exact hwf k h
      · have hk' : k = gs.length := by simp at hk; omega
        subst hk'
        simp
        omega
    · intro x
      rw [runG_snoc, hrun, gateValN_and, getD_map_apply ws x hi, getD_map_apply ws x hi',
        List.map_append]
      rfl
  | @or ws f g _ hf hg ih =>
    obtain ⟨gs, hlen, hwf, hrun⟩ := ih
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hg
    refine ⟨gs ++ [(1, i, i')], by simp; omega, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_or_ge k gs.length with h | h
      · rw [List.getElem_append_left h]
        exact hwf k h
      · have hk' : k = gs.length := by simp at hk; omega
        subst hk'
        simp
        omega
    · intro x
      rw [runG_snoc, hrun, gateValN_or, getD_map_apply ws x hi, getD_map_apply ws x hi',
        List.map_append]
      rfl
  | @not ws f _ hf ih =>
    obtain ⟨gs, hlen, hwf, hrun⟩ := ih
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    refine ⟨gs ++ [(2, i, i)], by simp; omega, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_or_ge k gs.length with h | h
      · rw [List.getElem_append_left h]
        exact hwf k h
      · have hk' : k = gs.length := by simp at hk; omega
        subst hk'
        simp
        omega
    · intro x
      rw [runG_snoc, hrun, gateValN_not, getD_map_apply ws x hi, List.map_append]
      rfl

/-- A wire list built gate by gate gives a well-formed circuit for its last wire. -/
theorem Builds.exists_circuit {n : ℕ} {ws : List ((Fin n → Bool) → Bool)} (h : Builds n ws)
    {f : (Fin n → Bool) → Bool} (hf : ws.getLast? = some f) :
    ∃ G, G + n = ws.length ∧ ∃ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
      WellFormed code ∧ evalTable code = f := by
  obtain ⟨gs, hlen, hwf, hrun⟩ := h.exists_gates
  obtain ⟨code, hcode, hw⟩ := exists_code n gs hwf
  refine ⟨gs.length, hlen, code, hcode, ?_⟩
  funext x
  unfold evalTable
  rw [hw, hrun, List.getLastD_eq_getLast?, List.getLast?_map, hf]
  rfl

end Circuits

section DNF

variable {n : ℕ}

theorem builds_nots (n : ℕ) (is : List (Fin n)) :
    ∃ ws, Builds n ws ∧ ws.length = n + is.length ∧
      (∀ i : Fin n, (fun x : Fin n → Bool => x i) ∈ ws) ∧
      ∀ i ∈ is, (fun x : Fin n → Bool => !x i) ∈ ws := by
  induction is with
  | nil =>
    refine ⟨_, Builds.base, by simp, ?_, by simp⟩
    intro i
    exact (List.mem_ofFn).mpr ⟨i, rfl⟩
  | cons i is ih =>
    obtain ⟨ws, hb, hlen, hproj, hneg⟩ := ih
    refine ⟨_, Builds.not hb (hproj i), by simp [hlen]; omega,
      fun i' => List.mem_append_left _ (hproj i'), ?_⟩
    intro i' hi'
    rcases List.mem_cons.mp hi' with h | h
    · subst h
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _ (hneg i' h)

/-- The AND of the literals `x i = p i` for `i` in a nonempty list, with one gate per further
literal; if there is a further literal, it is the last wire. -/
theorem builds_conj {ws : List ((Fin n → Bool) → Bool)} (hb : Builds n ws)
    (hlit : ∀ i b, (fun x : Fin n → Bool => x i == b) ∈ ws) (p : Fin n → Bool)
    (is : List (Fin n)) (i : Fin n) :
    ∃ ws', Builds n ws' ∧ ws'.length = ws.length + is.length ∧ (∀ f ∈ ws, f ∈ ws') ∧
      (fun x : Fin n → Bool => (i :: is).all (fun i => x i == p i)) ∈ ws' ∧
      (is ≠ [] → ws'.getLast? =
        some (fun x : Fin n → Bool => (i :: is).all (fun i => x i == p i))) := by
  induction is generalizing i with
  | nil =>
    refine ⟨ws, hb, by simp, fun f hf => hf, ?_, fun h => absurd rfl h⟩
    have : (fun x : Fin n → Bool => [i].all (fun i => x i == p i)) = fun x => x i == p i := by
      funext x
      simp
    rw [this]
    exact hlit i (p i)
  | cons i' is ih =>
    obtain ⟨ws', hb', hlen, hsub, hmem, -⟩ := ih i'
    have hfun : (fun x : Fin n → Bool => (fun x : Fin n → Bool => x i == p i) x &&
        (fun x : Fin n → Bool => (i' :: is).all (fun i => x i == p i)) x) =
        (fun x : Fin n → Bool => (i :: i' :: is).all (fun i => x i == p i)) := by
      funext x
      simp [List.all_cons]
    refine ⟨_, Builds.and hb' (hsub _ (hlit i (p i))) hmem, by simp [hlen]; omega,
      fun f hf => List.mem_append_left _ (hsub f hf), ?_, fun _ => ?_⟩
    · apply List.mem_append_right
      rw [List.mem_singleton]
      exact hfun.symm
    · rw [List.getLast?_append]
      simp only [List.getLast?_singleton, Option.some_or]
      rw [hfun]

/-- The DNF circuit of a nonempty list of points `p :: pts`: `n` NOT gates, `n` AND gates for the
first point and `n` gates (`n - 1` AND, one OR) for every further point. Its last wire is the
indicator of the list. -/
theorem builds_dnf (hn : 1 ≤ n) (p : Fin n → Bool) (pts : List (Fin n → Bool)) :
    ∃ ws, Builds n ws ∧ ws.length = 2 * n + n + pts.length * n ∧
      (∀ i b, (fun x : Fin n → Bool => x i == b) ∈ ws) ∧
      ws.getLast? = some (fun x => decide (x = p ∨ x ∈ pts)) := by
  have hne : List.finRange n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  induction pts with
  | nil =>
    obtain ⟨ws, hb, hlen, hproj, hneg⟩ := builds_nots n (List.finRange n)
    have hlit : ∀ i b, (fun x : Fin n → Bool => x i == b) ∈ ws := by
      intro i b
      cases b
      · have : (fun x : Fin n → Bool => x i == false) = fun x => !x i := by
          funext x
          cases x i <;> rfl
        rw [this]
        exact hneg i (List.mem_finRange i)
      · have : (fun x : Fin n → Bool => x i == true) = fun x => x i := by
          funext x
          cases x i <;> rfl
        rw [this]
        exact hproj i
    obtain ⟨ws', hb', hlen', hsub, -, hlast⟩ :=
      builds_conj hb hlit p (List.finRange n) ⟨0, hn⟩
    refine ⟨ws', hb', ?_, fun i b => hsub _ (hlit i b), ?_⟩
    · rw [hlen', hlen, List.length_finRange, List.length_nil]
      omega
    · rw [hlast hne]
      congr 1
      funext x
      rw [Bool.eq_iff_iff]
      simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
        forall_const, beq_iff_eq, decide_eq_true_eq, List.not_mem_nil, or_false]
      exact ⟨fun h => funext h.2, fun h => ⟨congrFun h _, fun i => congrFun h i⟩⟩
  | cons q pts ih =>
    obtain ⟨ws, hb, hlen, hlit, hlast⟩ := ih
    obtain ⟨ws', hb', hlen', hsub, hconj, -⟩ :=
      builds_conj hb hlit q (List.finRange n).tail ((List.finRange n).head hne)
    rw [List.cons_head_tail] at hconj
    have hacc : (fun x => decide (x = p ∨ x ∈ pts)) ∈ ws' := hsub _ (List.mem_of_getLast? hlast)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_8
    refine ⟨_, Builds.or hb' hacc hconj, ?_,
      fun i b => List.mem_append_left _ (hsub _ (hlit i b)), ?_⟩
    · have e1 : (pts.length + 1) * n = pts.length * n + n := Nat.succ_mul _ _
      have e2 : (List.finRange n).tail.length = n - 1 := by simp
      rw [List.length_append, List.length_singleton, hlen', hlen, e2, List.length_cons, e1]
      omega
    · rw [List.getLast?_append]
      simp only [List.getLast?_singleton, Option.some_or]
      congr 1
      funext x
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        forall_const, beq_iff_eq, List.mem_cons]
      constructor
      · rintro (h | h)
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl (funext h))
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (fun i => congrFun h i)
        · exact Or.inl (Or.inr h)

/-- The constant `false` with two gates: `x₀ ∧ ¬x₀`. -/
theorem builds_false (hn : 1 ≤ n) :
    ∃ ws, Builds n ws ∧ ws.length = n + 2 ∧ ws.getLast? = some (fun _ => false) := by
  have h0 : (fun x : Fin n → Bool => x ⟨0, hn⟩) ∈
      List.ofFn (fun (i : Fin n) (x : Fin n → Bool) => x i) := (List.mem_ofFn).mpr ⟨_, rfl⟩
  have hb1 := Builds.not Builds.base h0
  have hb2 := Builds.and hb1 (List.mem_append_left _ h0)
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  refine ⟨_, hb2, by simp, ?_⟩
  rw [List.getLast?_append]
  simp only [List.getLast?_singleton, Option.some_or]
  congr 1
  funext x
  simp

/-- Step 5a: a truth table whose ones lie in a set of `W` points has a circuit with at most
`W n + n` gates: `n` NOT gates, `W (n - 1)` AND gates and `W - 1` OR gates, and one more AND gate
(or, if the table is constantly `false`, two gates). -/
theorem exists_circuit_of_support (hn : 1 ≤ n) (X : (Fin n → Bool) → Bool)
    (Fs : Finset (Fin n → Bool)) (hFs : ∀ x, X x = true → x ∈ Fs) :
    ∃ G, (G ≤ Fs.card * n + n ∨ G ≤ 2) ∧ ∃ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
      WellFormed code ∧ evalTable code = X := by
  have hmem : ∀ x, x ∈ (Fs.filter (fun x => X x = true)).toList ↔ X x = true := by
    intro x
    simp only [Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hFs x h, h⟩⟩
  have hc : (Fs.filter (fun x => X x = true)).toList.length ≤ Fs.card := by
    rw [Finset.length_toList]
    exact Finset.card_filter_le _ _
  generalize (Fs.filter (fun x => X x = true)).toList = pts at hmem hc
  cases pts with
  | nil =>
    have hXf : (fun _ => false) = X := by
      funext x
      have h := hmem x
      cases hx : X x with
      | false => rfl
      | true => exact absurd (h.mpr hx) (by simp)
    obtain ⟨ws, hb, hlen, hlast⟩ := builds_false hn
    rw [hXf] at hlast
    obtain ⟨G, hG, code, hcode, hev⟩ := hb.exists_circuit hlast
    exact ⟨G, Or.inr (by omega), code, hcode, hev⟩
  | cons p rest =>
    have hXf : (fun x => decide (x = p ∨ x ∈ rest)) = X := by
      funext x
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hmem x, List.mem_cons]
    obtain ⟨ws, hb, hlen, -, hlast⟩ := builds_dnf hn p rest
    rw [hXf] at hlast
    obtain ⟨G, hG, code, hcode, hev⟩ := hb.exists_circuit hlast
    refine ⟨G, Or.inl ?_, code, hcode, hev⟩
    rw [List.length_cons] at hc
    have h1 := Nat.mul_le_mul_right n hc
    have e1 : (rest.length + 1) * n = rest.length * n + n := Nat.succ_mul _ _
    omega

private theorem wm__gh_jkivilin_13ca31c7_8 : True := trivial

theorem complexity_le_of_support (hn : 2 ≤ n) (X : (Fin n → Bool) → Bool)
    (Fs : Finset (Fin n → Bool)) (hFs : ∀ x, X x = true → x ∈ Fs) :
    complexity X ≤ Fs.card * n + n := by
  obtain ⟨G, hG, code, hcode, hev⟩ := exists_circuit_of_support (by omega) X Fs hFs
  have hmem : G ∈ {G | ∃ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
      WellFormed code ∧ evalTable code = X} := ⟨code, hcode, hev⟩
  have h1 := Nat.sInf_le hmem
  rcases hG with h | h
  · exact h1.trans h
  · exact h1.trans (h.trans (by omega))

/-- A table that no circuit with at most `G` gates computes (even allowing gates that read wires
not yet defined) has complexity above `G`. -/
theorem lt_complexity_of_notMem (hn : 1 ≤ n) {G : ℕ} {X : (Fin n → Bool) → Bool}
    (h : X ∉ tablesAtMost G n) : G < complexity X := by
  by_contra hcon
  have hne : {G | ∃ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
      WellFormed code ∧ evalTable code = X}.Nonempty := by
    obtain ⟨G', -, code, hcode, hev⟩ :=
      exists_circuit_of_support hn X Finset.univ (fun x _ => Finset.mem_univ x)
    exact ⟨G', code, hcode, hev⟩
  obtain ⟨code, -, hev⟩ := Nat.sInf_mem hne
  exact h (mem_tablesAtMost.mpr ⟨complexity X, not_lt.mp hcon, code, hev⟩)

/-- For `n ≥ 1` the complexity is a minimum: some well-formed circuit with `complexity X` gates
computes `X`, and none with fewer gates does. -/
theorem complexity_spec (hn : 1 ≤ n) (X : (Fin n → Bool) → Bool) :
    (∃ code : Fin (complexity X) → Fin 3 × Fin (complexity X + n) × Fin (complexity X + n),
      WellFormed code ∧ evalTable code = X) ∧
    ∀ G, (∃ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
      WellFormed code ∧ evalTable code = X) → complexity X ≤ G := by
  have hne : {G | ∃ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
      WellFormed code ∧ evalTable code = X}.Nonempty := by
    obtain ⟨G', -, code, hcode, hev⟩ :=
      exists_circuit_of_support hn X Finset.univ (fun x _ => Finset.mem_univ x)
    exact ⟨G', code, hcode, hev⟩
  exact ⟨Nat.sInf_mem hne, fun G hG => Nat.sInf_le hG⟩

/-- A lower bound on the complexity from the absence of smaller circuits. -/
theorem le_complexity (hn : 1 ≤ n) {X : (Fin n → Bool) → Bool} {k : ℕ}
    (h : ∀ G < k, ∀ code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n),
      WellFormed code → evalTable code ≠ X) : k ≤ complexity X := by
  by_contra hcon
  obtain ⟨code, hcode, hev⟩ := (complexity_spec hn X).1
  exact h (complexity X) (not_le.mp hcon) code hcode hev

end DNF

/-! ### Step 1 (few reads), Step 5 (counting) and the combinatorial core of the theorem -/

section Assembly

/-- If the table determines the content bits in `C`, every fibre of the map from contents to
tables has at most `2 ^ (|D| - |C|)` elements. -/
theorem card_fibre_le {D T : Type*} [Fintype D] [DecidableEq D] [DecidableEq T]
    (Xf : (D → Bool) → T) (C : Finset D)
    (hdet : ∀ ω ω', Xf ω = Xf ω' → ∀ d ∈ C, ω d = ω' d) (t : T) :
    (univ.filter (fun ω => Xf ω = t)).card ≤ 2 ^ (Fintype.card D - C.card) := by
  classical
  have hcard : Fintype.card ({d // d ∉ C} → Bool) = 2 ^ (Fintype.card D - C.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← hcard, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun ω (d : {d // d ∉ C}) => ω d.1)
  · intro ω _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro ω hω ω' hω' heq
    have h1 : Xf ω = Xf ω' := by
      rw [(mem_filter.mp (Finset.mem_coe.mp hω)).2, (mem_filter.mp (Finset.mem_coe.mp hω')).2]
    funext d
    by_cases hd : d ∈ C
    · exact hdet ω ω' h1 d hd
    · exact congrFun heq ⟨d, hd⟩

/-- Step 1: if the program is shorter than `N K / 2`, more than half of the `N` positions are
read at most `K` times. -/
theorem few_reads {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℕ → ι) (R K : ℕ)
    (h : 2 * R < Fintype.card ι * K) :
    Fintype.card ι < 2 * (univ.filter (fun x => occ σ (range R) x ≤ K)).card := by
  have hsum : R = ∑ x : ι, occ σ (range R) x := by
    have H : Set.MapsTo σ ↑(range R) ↑(univ : Finset ι) :=
      fun p _ => Finset.mem_coe.mpr (mem_univ _)
    have := Finset.card_eq_sum_card_fiberwise H
    rw [Finset.card_range] at this
    exact this
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun x => occ σ (range R) x ≤ K)
  rw [Finset.card_univ] at hsplit
  have hbad : (univ.filter (fun x => ¬ occ σ (range R) x ≤ K)).card * (K + 1) ≤ R := by
    calc (univ.filter (fun x => ¬ occ σ (range R) x ≤ K)).card * (K + 1)
        = (univ.filter (fun x => ¬ occ σ (range R) x ≤ K)).card • (K + 1) := by rw [smul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (fun x => ¬ occ σ (range R) x ≤ K), occ σ (range R) x :=
          Finset.card_nsmul_le_sum _ _ _ (fun x hx => by
            have := (mem_filter.mp hx).2
            omega)
      _ ≤ ∑ x : ι, occ σ (range R) x :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = R := hsum.symm
  by_contra hcon
  push Not at hcon
  have h1 : Fintype.card ι ≤ 2 * (univ.filter (fun x => ¬ occ σ (range R) x ≤ K)).card := by
    omega
  have h2 : Fintype.card ι * K ≤ 2 * R := by
    calc Fintype.card ι * K ≤ 2 * (univ.filter (fun x => ¬ occ σ (range R) x ≤ K)).card * K :=
          Nat.mul_le_mul_right K h1
      _ ≤ 2 * ((univ.filter (fun x => ¬ occ σ (range R) x ≤ K)).card * (K + 1)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 2 * R := Nat.mul_le_mul_left 2 hbad
  omega

/-- The block contents as a function of cell and offset. -/
def hget {L' l : ℕ} (ω : Fin L' × Fin l → Bool) (c i : ℕ) : Bool :=
  if h : c < L' ∧ i < l then ω (⟨c, h.1⟩, ⟨i, h.2⟩) else false

/-- The combinatorial core: for parameters satisfying three numeric conditions, every program
takes the same value on a sparse truth table and on one that no circuit with at most `G` gates
computes. -/
theorem core {S : Type*} [Monoid S] [Fintype S] {n : ℕ} (hn : 2 ≤ n)
    (P : List ((Fin n → Bool) × (Bool → S))) {t q : ℕ} (ht : 1 ≤ t)
    (hS : ∀ x : S, x ^ (t + q) = x ^ t) (K l m G : ℕ) (hK : 1 ≤ K) (hl : 2 ≤ l)
    (hlen : 2 * P.length < 2 ^ n * K)
    (hchain : 4 * ((2 * t + m * q) ^ (Fintype.card S ^ (K * 2)) * l) ^ (3 ^ (K - 1)) ≤ 2 ^ n)
    (hcount : (2 ^ n) ^ (2 * t + m * q + 1) * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) <
      2 ^ ((t + m * q) * l)) :
    ∃ Xv Xu : (Fin n → Bool) → Bool, complexity Xv ≤ t * l * n + n ∧ G < complexity Xu ∧
      progVal P Xv = progVal P Xu := by
  classical
  have hl0 : 0 < l := by omega
  have hcardι : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  -- Step 1
  have hJ := few_reads (rd P) P.length K (by rw [hcardι]; exact hlen)
  rw [hcardι] at hJ
  -- Step 2
  obtain ⟨L, e, j, c, dir, he, -, hJcard, -, hjK, hc0, hcj, hcm, hmono⟩ :=
    sweep_lemma K hK (rd P) P.length (univ.filter (fun x => occ (rd P) (range P.length) x ≤ K))
      (fun x hx => (mem_filter.mp hx).2)
  -- the grid
  have hY : (2 * t + m * q) ^ (Fintype.card S ^ (K * 2)) * l ≤ L := by
    by_contra hcon
    push Not at hcon
    have h1 : (L + 1) ^ (3 ^ (K - 1)) ≤
        ((2 * t + m * q) ^ (Fintype.card S ^ (K * 2)) * l) ^ (3 ^ (K - 1)) :=
      Nat.pow_le_pow_left (by omega) _
    omega
  have hL'l : L / l * l ≤ L := Nat.div_mul_le_self L l
  have hrL' : (2 * t + m * q) ^ (Fintype.card S ^ (K * 2)) ≤ L / l :=
    (Nat.le_div_iff_mul_le hl0).mpr hY
  have hr_le : 2 * t + m * q ≤ L / l := by
    have hpos : Fintype.card S ^ (K * 2) ≠ 0 := by
      have : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨1⟩
      positivity
    exact (Nat.le_self_pow hpos _).trans hrL'
  have hL2 : L ≤ 2 ^ n := by
    have := Fintype.card_le_of_injective e he
    simpa using this
  have hL'2 : L / l + 1 ≤ 2 ^ n := by
    have h1 : L / l * 2 ≤ L / l * l := Nat.mul_le_mul_left _ hl
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  generalize hL' : L / l = L' at hL'l hrL' hr_le hL'2
  -- Step 5: choose the contents
  have hBle : (t + m * q) * l ≤ L' * l := Nat.mul_le_mul_right l (by omega)
  have hfib : ∀ (ch : {a : Fin (2 * t + m * q + 1) → Fin (L' + 1) // StrictMono a})
      (T : (Fin n → Bool) → Bool),
      (univ.filter (fun ω : Fin L' × Fin l → Bool =>
        tab e l (cellsOf (chainN ch.1) (2 * t + m * q) (wU t m q)) (hget ω) = T)).card ≤
        2 ^ (L' * l - (t + m * q) * l) := by
    rintro ⟨a, ha⟩ T
    have hg := chainN_lt ha
    have hgr : chainN a (2 * t + m * q) ≤ L' := by
      rw [chainN_of_lt a (by omega)]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_9
      have := (a ⟨2 * t + m * q, by omega⟩).isLt
      omega
    have hlt : ∀ k, k < 2 * t + m * q → chainN a k < L' := fun k hk =>
      lt_of_lt_of_le (chain_lt hg k _ hk le_rfl) hgr
    have hfinj : Function.Injective (fun k : Fin (t + m * q) =>
        (⟨chainN a k.val, hlt k.val (by omega)⟩ : Fin L')) := by
      intro k k' hkk
      have hv : chainN a k.val = chainN a k'.val := congrArg Fin.val hkk
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · have := chain_lt hg k.val k'.val h (by omega)
        omega
      · have := chain_lt hg k'.val k.val h (by omega)
        omega
    have hC : ((univ.image (fun k : Fin (t + m * q) =>
        (⟨chainN a k.val, hlt k.val (by omega)⟩ : Fin L'))) ×ˢ (univ : Finset (Fin l))).card =
        (t + m * q) * l := by
      rw [Finset.card_product, Finset.card_image_of_injective _ hfinj]
      simp
    have := card_fibre_le (fun ω : Fin L' × Fin l → Bool =>
        tab e l (cellsOf (chainN a) (2 * t + m * q) (wU t m q)) (hget ω))
      ((univ.image (fun k : Fin (t + m * q) =>
        (⟨chainN a k.val, hlt k.val (by omega)⟩ : Fin L'))) ×ˢ (univ : Finset (Fin l))) ?_ T
    · rw [hC] at this
      simpa using this
    · intro ω ω' hω d hd
      obtain ⟨d1, d2⟩ := d
      rw [Finset.mem_product] at hd
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hd.1
      have hd1 : chainN a k.val = d1.val := congrArg Fin.val hk
      have hk' : k.val < 2 * t + m * q := by omega
      have hidx : d1.val * l + d2.val < L := by
        have h1 : d1.val * l + d2.val < (d1.val + 1) * l := by
          rw [Nat.succ_mul]
          have := d2.isLt
          omega
        have h2 : (d1.val + 1) * l ≤ L' * l := Nat.mul_le_mul_right l d1.isLt
        omega
      have hdiv : (d1.val * l + d2.val) / l = d1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hl0, Nat.div_eq_of_lt d2.isLt, zero_add]
      have hmod : (d1.val * l + d2.val) % l = d2.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d2.isLt]
      have hcell : cellsOf (chainN a) (2 * t + m * q) (wU t m q) d1.val = true := by
        exact (cellsOf_true_iff _ _ _ _).mpr ⟨k.val, hk', by simp [wU], hd1⟩
      have hval : ∀ ω'' : Fin L' × Fin l → Bool,
          tab e l (cellsOf (chainN a) (2 * t + m * q) (wU t m q)) (hget ω'')
            (e ⟨d1.val * l + d2.val, hidx⟩) = ω'' (d1, d2) := by
        intro ω''
        rw [tab_apply he]
        simp only [hdiv, hmod, hcell, Bool.true_and]
        simp [hget]
      have := congrFun hω (e ⟨d1.val * l + d2.val, hidx⟩)
      simp only [hval] at this
      exact this
  have hCh : Fintype.card {a : Fin (2 * t + m * q + 1) → Fin (L' + 1) // StrictMono a} ≤
      (2 ^ n) ^ (2 * t + m * q + 1) := by
    calc Fintype.card {a : Fin (2 * t + m * q + 1) → Fin (L' + 1) // StrictMono a}
        ≤ Fintype.card (Fin (2 * t + m * q + 1) → Fin (L' + 1)) := Fintype.card_subtype_le _
      _ = (L' + 1) ^ (2 * t + m * q + 1) := by simp
      _ ≤ (2 ^ n) ^ (2 * t + m * q + 1) := Nat.pow_le_pow_left hL'2 _
  have hbound : Fintype.card {a : Fin (2 * t + m * q + 1) → Fin (L' + 1) // StrictMono a} *
      ((G + 1) * (3 * ((G + n) * (G + n))) ^ G * 2 ^ (L' * l - (t + m * q) * l)) <
      Fintype.card (Fin L' × Fin l → Bool) := by
    have hΩ : Fintype.card (Fin L' × Fin l → Bool) = 2 ^ (L' * l) := by simp
    rw [hΩ]
    calc Fintype.card {a : Fin (2 * t + m * q + 1) → Fin (L' + 1) // StrictMono a} *
          ((G + 1) * (3 * ((G + n) * (G + n))) ^ G * 2 ^ (L' * l - (t + m * q) * l))
        ≤ (2 ^ n) ^ (2 * t + m * q + 1) *
          ((G + 1) * (3 * ((G + n) * (G + n))) ^ G * 2 ^ (L' * l - (t + m * q) * l)) :=
          Nat.mul_le_mul_right _ hCh
      _ = ((2 ^ n) ^ (2 * t + m * q + 1) * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G)) *
          2 ^ (L' * l - (t + m * q) * l) := by ring
      _ < 2 ^ ((t + m * q) * l) * 2 ^ (L' * l - (t + m * q) * l) :=
          Nat.mul_lt_mul_of_pos_right hcount (by positivity)
      _ = 2 ^ (L' * l) := by
          rw [← pow_add]
          congr 1
          omega
  obtain ⟨ω, hω⟩ := exists_avoiding_circuits G
    (fun (ch : {a : Fin (2 * t + m * q + 1) → Fin (L' + 1) // StrictMono a})
      (ω : Fin L' × Fin l → Bool) =>
      tab e l (cellsOf (chainN ch.1) (2 * t + m * q) (wU t m q)) (hget ω))
    (2 ^ (L' * l - (t + m * q) * l)) hfib hbound
  -- Steps 3 and 4: the chain
  obtain ⟨a, ha, hval⟩ := exists_chain_same P e he j c dir hc0 hcj hcm hmono hjK hl0 ht hS m
    (hget ω) (n' := L' + 1) (by omega)
  refine ⟨tab e l (cellsOf (chainN a) (2 * t + m * q) (wV t)) (hget ω),
    tab e l (cellsOf (chainN a) (2 * t + m * q) (wU t m q)) (hget ω), ?_,
    lt_complexity_of_notMem (by omega) (hω ⟨a, ha⟩), hval.symm⟩
  -- Step 5a: the table of `v` is sparse
  have hsupp : ∀ x, tab e l (cellsOf (chainN a) (2 * t + m * q) (wV t)) (hget ω) x = true →
      x ∈ (range t ×ˢ range l).image (fun ki : ℕ × ℕ =>
        if hh : chainN a ki.1 * l + ki.2 < L then e ⟨chainN a ki.1 * l + ki.2, hh⟩
        else default) := by
    intro x hx
    obtain ⟨a', rfl, hcell, -⟩ := (tab_true_iff _ _ _ _ _).mp hx
    obtain ⟨k, -, hwk, hgk⟩ := (cellsOf_true_iff _ _ _ _).mp hcell
    have hkt : k < t := by simpa [wV] using hwk
    have hidx : chainN a k * l + a'.val % l = a'.val := by
      rw [hgk]
      exact Nat.div_add_mod' _ _
    refine Finset.mem_image.mpr ⟨(k, a'.val % l), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨mem_range.mpr hkt, mem_range.mpr (Nat.mod_lt _ hl0)⟩
    · have hh : chainN a k * l + a'.val % l < L := by rw [hidx]; exact a'.isLt
      simp only [hh, ↓reduceDIte]
      congr 1
      exact Fin.ext hidx
  have hcardF : ((range t ×ˢ range l).image (fun ki : ℕ × ℕ =>
        if hh : chainN a ki.1 * l + ki.2 < L then e ⟨chainN a ki.1 * l + ki.2, hh⟩
        else default)).card ≤ t * l := by
    calc _ ≤ (range t ×ˢ range l).card := Finset.card_image_le
      _ = t * l := by simp
  exact (complexity_le_of_support hn _ _ hsupp).trans
    (by have := Nat.mul_le_mul_right n hcardF; omega)

end Assembly

/-! ### Constants and the arithmetic of Steps 5c and 6 -/

section Arithmetic

/-- Every finite monoid satisfies an identity `x ^ (t + q) = x ^ t` with `t, q ≥ 1`. -/
theorem exists_pow_identity (S : Type*) [Monoid S] [Finite S] :
    ∃ t q : ℕ, 1 ≤ t ∧ 1 ≤ q ∧ ∀ x : S, x ^ (t + q) = x ^ t := by
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun (k : ℕ) (x : S) => x ^ k)
  have key : ∀ i j : ℕ, i < j → (fun x : S => x ^ i) = (fun x : S => x ^ j) →
      ∃ t q : ℕ, 1 ≤ t ∧ 1 ≤ q ∧ ∀ x : S, x ^ (t + q) = x ^ t := by
    intro i j hlt h
    refine ⟨i + 1, j - i, by omega, by omega, fun x => ?_⟩
    have hx : x ^ i = x ^ j := congrFun h x
    have e : i + 1 + (j - i) = j + 1 := by omega
    rw [e, pow_succ, pow_succ, hx]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hf
  · exact key j i h hf.symm

/-- Step 5c: the union bound inequality, from `l ≥ 2n`, `G ≤ 8 n t l` and `9 n t l ≤ 2 ^ lam`,
with `m = 34 (lam + 1) n t`. -/
theorem count_condition {n t q l G lam : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hl : 2 * n ≤ l) (hG : G ≤ 8 * (n * t * l)) (hlam : 9 * (n * t * l) ≤ 2 ^ lam) :
    (2 ^ n) ^ (2 * t + 34 * (lam + 1) * n * t * q + 1) *
      ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) <
      2 ^ ((t + 34 * (lam + 1) * n * t * q) * l) := by
  have hnt : 1 ≤ n * t := Nat.mul_pos hn ht
  have hA1 : n ≤ n * t * l := by
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * (t * l) := Nat.mul_le_mul_left n (Nat.mul_pos ht (by omega))
      _ = n * t * l := (mul_assoc n t l).symm
  have hG1 : G + 1 ≤ 2 ^ lam := by omega
  have hGn : G + n ≤ 2 ^ lam := by omega
  have h3 : 3 * ((G + n) * (G + n)) ≤ 2 ^ (2 * lam + 2) := by
    have : (G + n) * (G + n) ≤ 2 ^ lam * 2 ^ lam := Nat.mul_le_mul hGn hGn
    have e : 2 ^ (2 * lam + 2) = 4 * (2 ^ lam * 2 ^ lam) := by
      rw [pow_add, two_mul, pow_add]
      ring
    omega
  have h4 : (3 * ((G + n) * (G + n))) ^ G ≤ 2 ^ ((2 * lam + 2) * G) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h3 G
  have h5 : (2 ^ n) ^ (2 * t + 34 * (lam + 1) * n * t * q + 1) *
      ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) ≤
      2 ^ (n * (2 * t + 34 * (lam + 1) * n * t * q + 1) + (lam + (2 * lam + 2) * G)) := by
    have e0 : 2 ^ (n * (2 * t + 34 * (lam + 1) * n * t * q + 1) + (lam + (2 * lam + 2) * G)) =
        (2 ^ n) ^ (2 * t + 34 * (lam + 1) * n * t * q + 1) *
          (2 ^ lam * 2 ^ ((2 * lam + 2) * G)) := by
      rw [pow_add, pow_add, pow_mul]
    rw [e0]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hG1 h4)
  refine lt_of_le_of_lt h5 (Nat.pow_lt_pow_right (by norm_num) ?_)
  -- the exponent inequality
  have hGG : (2 * lam + 2) * G ≤ 16 * ((lam + 1) * (n * t * l)) := by
    calc (2 * lam + 2) * G ≤ (2 * lam + 2) * (8 * (n * t * l)) := Nat.mul_le_mul_left _ hG
      _ = 16 * ((lam + 1) * (n * t * l)) := by ring
  have hUl : 34 * ((lam + 1) * (n * t * l)) ≤ 34 * (lam + 1) * n * t * q * l := by
    calc 34 * ((lam + 1) * (n * t * l)) = 34 * (lam + 1) * n * t * 1 * l := by ring
      _ ≤ 34 * (lam + 1) * n * t * q * l :=
          Nat.mul_le_mul_right l (Nat.mul_le_mul_left _ hq)
  have hnU : 2 * (n * (34 * (lam + 1) * n * t * q)) ≤ 34 * (lam + 1) * n * t * q * l := by
    calc 2 * (n * (34 * (lam + 1) * n * t * q)) = 34 * (lam + 1) * n * t * q * (2 * n) := by ring
      _ ≤ 34 * (lam + 1) * n * t * q * l := Nat.mul_le_mul_left _ hl
  have hB : n * t * l + lam ≤ (lam + 1) * (n * t * l) := by
    have : lam * 1 ≤ lam * (n * t * l) := Nat.mul_le_mul_left lam (by omega)
    have e : (lam + 1) * (n * t * l) = lam * (n * t * l) + n * t * l := by ring
    omega
  have hA : 2 * (n * t) ≤ n * t * l := by
    calc 2 * (n * t) = n * t * 2 := by ring
      _ ≤ n * t * l := Nat.mul_le_mul_left _ (by omega)
  have htl : 2 * n ≤ t * l := by
    calc 2 * n ≤ l := hl
      _ = 1 * l := (one_mul l).symm
      _ ≤ t * l := Nat.mul_le_mul_right l ht
  have e1 : n * (2 * t + 34 * (lam + 1) * n * t * q + 1) =
      2 * (n * t) + n * (34 * (lam + 1) * n * t * q) + n := by ring
  have e2 : (t + 34 * (lam + 1) * n * t * q) * l = t * l + 34 * (lam + 1) * n * t * q * l := by
    ring
  rw [e1, e2]
  omega

/-- Step 6: the chain condition, from bounds in powers of two. -/
theorem chain_condition {n r l rho lam E F W : ℕ} (hr : r ≤ 2 ^ rho) (hl : l ≤ 2 ^ lam)
    (hE : 1 ≤ E) (hEF : E * F ≤ W) (hn : 2 + (rho + lam) * W ≤ n) :
    4 * (r ^ E * l) ^ F ≤ 2 ^ n := by
  have h1 : r ^ E * l ≤ 2 ^ (rho * E + lam) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hr E) hl
  have h2 : (r ^ E * l) ^ F ≤ 2 ^ ((rho * E + lam) * F) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 F
  have h3 : (rho * E + lam) * F ≤ (rho + lam) * W := by
    calc (rho * E + lam) * F ≤ (rho * E + lam * E) * F :=
          Nat.mul_le_mul_right F (Nat.add_le_add_left (Nat.le_mul_of_pos_right lam hE) _)
      _ = (rho + lam) * (E * F) := by ring
      _ ≤ (rho + lam) * W := Nat.mul_le_mul_left _ hEF
  calc 4 * (r ^ E * l) ^ F ≤ 2 ^ 2 * 2 ^ ((rho * E + lam) * F) := by
        norm_num
        exact h2
    _ = 2 ^ (2 + (rho * E + lam) * F) := (pow_add 2 2 _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic

/-! ### The asymptotic inequalities -/

section Analysis

/-- For `β < 1`, eventually `2 + C log₂ n · n ^ β ≤ n`. -/
theorem eventually_bound (β : ℝ) (hβ : β < 1) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 + C * (Real.logb 2 n * (n : ℝ) ^ β) ≤ n := by
  have hεpos : 0 < (1 - β) / 2 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC'nn : 0 ≤ C / ((1 - β) / 2 * Real.log 2) := div_nonneg hC (by positivity)
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 - β) / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hεpos).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * (C / ((1 - β) / 2 * Real.log 2))),
    Filter.eventually_ge_atTop 4] with n h1 h2
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast h2
  have hnpos : (0 : ℝ) < n := by linarith
  generalize hε : (1 - β) / 2 = ε at *
  have hlog : Real.logb 2 n ≤ (n : ℝ) ^ ε / (ε * Real.log 2) := by
    unfold Real.logb
    rw [div_le_div_iff₀ hlog2 (by positivity)]
    have := Real.log_le_rpow_div hnpos.le hεpos
    rw [le_div_iff₀ hεpos] at this
    nlinarith
  have hpow : (n : ℝ) ^ ε * (n : ℝ) ^ β = (n : ℝ) ^ (1 - ε) := by
    rw [← Real.rpow_add hnpos]
    congr 1
    rw [← hε]
    ring
  have hnβ : 0 ≤ (n : ℝ) ^ β := by positivity
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_10
  have hnε : 0 < (n : ℝ) ^ ε := by positivity
  have h3 : C * (Real.logb 2 n * (n : ℝ) ^ β) ≤ C / (ε * Real.log 2) * (n : ℝ) ^ (1 - ε) := by
    calc C * (Real.logb 2 n * (n : ℝ) ^ β)
        ≤ C * ((n : ℝ) ^ ε / (ε * Real.log 2) * (n : ℝ) ^ β) := by gcongr
      _ = C / (ε * Real.log 2) * ((n : ℝ) ^ ε * (n : ℝ) ^ β) := by ring
      _ = C / (ε * Real.log 2) * (n : ℝ) ^ (1 - ε) := by rw [hpow]
  have h4 : (n : ℝ) ^ (1 - ε) = n / (n : ℝ) ^ ε := by
    rw [Real.rpow_sub hnpos, Real.rpow_one]
  have h5 : C / (ε * Real.log 2) * (n : ℝ) ^ (1 - ε) ≤ n / 2 := by
    rw [h4, ← mul_div_assoc, div_le_div_iff₀ hnε (by norm_num)]
    nlinarith
  linarith

/-- `a ^ K ≤ a · n ^ (2 κ log₂ a)` for `K = ⌊2 κ log₂ n⌋ + 1`. -/
theorem pow_K_le {a : ℝ} (ha : 1 ≤ a) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    a ^ (⌊2 * κ * Real.logb 2 n⌋₊ + 1) ≤ a * (n : ℝ) ^ (2 * κ * Real.logb 2 a) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 ≤ 2 * κ * Real.logb 2 n := by
    have : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn'
    positivity
  rw [pow_succ, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc a ^ ⌊2 * κ * Real.logb 2 n⌋₊ = a ^ ((⌊2 * κ * Real.logb 2 n⌋₊ : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ a ^ (2 * κ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le ha (Nat.floor_le hy)
    _ = (n : ℝ) ^ (2 * κ * Real.logb 2 a) := by
        rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
        congr 1
        unfold Real.logb
        ring

/-- The exponent `2 κ log₂ (3 s²)` is below 1 for `κ = 1 / (4 log₂ (3 s))`. -/
theorem beta_lt_one (s : ℕ) (hs : 1 ≤ s) :
    2 * (1 / (4 * Real.logb 2 (3 * s))) * Real.logb 2 (3 * (s : ℝ) ^ 2) < 1 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h3 : 0 < Real.logb 2 (3 * s) := Real.logb_pos (by norm_num) (by linarith)
  have h1 : Real.logb 2 (3 * (s : ℝ) ^ 2) < Real.logb 2 ((3 * s) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by positivity) (by nlinarith)
  rw [Real.logb_pow] at h1
  have e : 2 * (1 / (4 * Real.logb 2 (3 * s))) * Real.logb 2 (3 * (s : ℝ) ^ 2) =
      Real.logb 2 (3 * (s : ℝ) ^ 2) / (2 * Real.logb 2 (3 * s)) := by
    field_simp
    ring
  rw [e, div_lt_one (by positivity)]
  push_cast at h1
  linarith

/-- `⌈log₂ n⌉ ≤ 2 log₂ n` for `n ≥ 2`. -/
theorem clog_le_two_logb {n : ℕ} (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
  have h1 : 2 ^ (Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h2 : ((2 : ℝ)) ^ (((Nat.clog 2 n).pred : ℕ) : ℝ) < n := by
    rw [Real.rpow_natCast]
    exact_mod_cast h1
  have h3 : (((Nat.clog 2 n).pred : ℕ) : ℝ) < Real.logb 2 n :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mpr h2
  have h4 : (((Nat.clog 2 n).pred : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos]
    simp
  have h5 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hn'
  linarith

end Analysis

/-! ### The theorem -/

section Main

/-- The constant `κ = 1 / (4 log₂ (3 |S|))` of the theorem. -/
noncomputable def kappa (s : ℕ) : ℝ := 1 / (4 * Real.logb 2 (3 * s))

/-- Step 6, the block length `l = ⌊(n ^ (c - 1) - 1) / t⌋` and the gate bound `G = ⌊2 n ^ c⌋`:
for `n ^ (c - 2) ≥ 2t + 2` they satisfy `l ≥ 2n`, `t l n + n ≤ n ^ c < (G + 1) / 2` and
`G ≤ 8 n t l`. -/
theorem exists_l_G {t : ℕ} (ht : 1 ≤ t) (c : ℝ) (n : ℕ) (hn2 : 2 ≤ n)
    (hB : (2 * t + 2 : ℝ) ≤ (n : ℝ) ^ (c - 2)) :
    ∃ l G : ℕ, 2 * n ≤ l ∧ l ≤ n ^ ⌈c⌉₊ ∧ G ≤ 8 * (n * t * l) ∧
      ((t * l * n + n : ℕ) : ℝ) ≤ (n : ℝ) ^ c ∧ 2 * (n : ℝ) ^ c < ((G + 1 : ℕ) : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpow1 : (n : ℝ) ^ (c - 1) = n * (n : ℝ) ^ (c - 2) := by
    have : c - 1 = 1 + (c - 2) := by ring
    rw [this, Real.rpow_add hnpos, Real.rpow_one]
  have hpowc : (n : ℝ) ^ c = (n : ℝ) ^ (c - 1) * n := by
    have : c = (c - 1) + 1 := by ring
    conv_lhs => rw [this]
    rw [Real.rpow_add hnpos, Real.rpow_one]
  have hceil : (n : ℝ) ^ (c - 1) ≤ (n : ℝ) ^ ((⌈c⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by have := Nat.le_ceil c; linarith)
  rw [Real.rpow_natCast] at hceil
  rw [hpowc]
  generalize (n : ℝ) ^ (c - 1) = np at hpow1 hceil ⊢
  have hnp_ge : (2 * t + 2) * (n : ℝ) ≤ np := by
    rw [hpow1]
    nlinarith
  have harg : 0 ≤ (np - 1) / t := by
    apply div_nonneg
    · nlinarith
    · linarith
  have hl_le : (t : ℝ) * (⌊(np - 1) / t⌋₊ : ℕ) ≤ np - 1 := by
    have := Nat.floor_le harg
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hl_gt : np - 1 < (t : ℝ) * (⌊(np - 1) / t⌋₊ : ℕ) + t := by
    have := Nat.lt_floor_add_one ((np - 1) / t)
    rw [div_lt_iff₀ (by linarith)] at this
    linarith
  have hl2n : 2 * n ≤ ⌊(np - 1) / t⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  generalize ⌊(np - 1) / t⌋₊ = l at hl_le hl_gt hl2n
  have hlR : (2 : ℝ) * n ≤ l := by exact_mod_cast hl2n
  have hGlt : 2 * (np * n) < (⌊2 * (np * n)⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have hnp0 : 0 ≤ np := le_trans (by positivity) hnp_ge
  have hGle : ((⌊2 * (np * n)⌋₊ : ℕ) : ℝ) ≤ 2 * (np * n) :=
    Nat.floor_le (mul_nonneg (by norm_num) (mul_nonneg hnp0 hnpos.le))
  generalize ⌊2 * (np * n)⌋₊ = G at hGlt hGle
  refine ⟨l, G, hl2n, ?_, ?_, ?_, ?_⟩
  · have h1 : (l : ℝ) ≤ ((n ^ ⌈c⌉₊ : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h1
  · have h1 : (G : ℝ) < 8 * ((n : ℝ) * t * l) := by
      have h2 : np < (t : ℝ) * l + t + 1 := by linarith
      have h3 : (t : ℝ) + 1 ≤ 3 * (t * l) := by nlinarith
      nlinarith
    exact_mod_cast h1.le
  · push_cast
    have h5 : (t : ℝ) * l * n ≤ (np - 1) * n := mul_le_mul_of_nonneg_right hl_le hnpos.le
    linarith
  · push_cast
    linarith

/-- Step 6, the chain condition in logarithmic form: with `K = ⌊2 κ log₂ n⌋ + 1` and `lam`
logarithmic in `n`, the asymptotic condition `hA` gives `2 + (ρ + lam) (3 s²) ^ K ≤ n`. -/
theorem grid_exponent_bound {s : ℕ} (hs1 : 1 ≤ s) {n : ℕ} (hn2 : 2 ≤ n) {c₀ c₂ cc lam : ℕ}
    (hlam_le : lam ≤ c₂ + Nat.clog 2 n * (cc + 1))
    (hA : 2 + (6 * ((c₀ + 2 * c₂ + 2 * cc + 3 : ℕ) : ℝ) * (s : ℝ) ^ 2) *
        (Real.logb 2 n * (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2))) ≤ n) :
    2 + (c₀ + lam + Nat.clog 2 n + lam) *
      (3 * s ^ 2) ^ (⌊2 * kappa s * Real.logb 2 n⌋₊ + 1) ≤ n := by
  have hn1 : 1 ≤ n := by omega
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hlog3 : 0 < Real.logb 2 (3 * (s : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  have hκpos : 0 < kappa s := by
    unfold kappa
    positivity
  have hνpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hνR : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 n := clog_le_two_logb hn2
  have hlogn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  have hW : (((3 * s ^ 2) ^ (⌊2 * kappa s * Real.logb 2 n⌋₊ + 1) : ℕ) : ℝ) ≤ 3 * (s : ℝ) ^ 2 *
      (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2)) := by
    push_cast
    exact pow_K_le (by nlinarith) hκpos.le hn1
  generalize (3 * s ^ 2) ^ (⌊2 * kappa s * Real.logb 2 n⌋₊ + 1) = W at hW ⊢
  generalize Nat.clog 2 n = ν at hlam_le hνpos hνR ⊢
  have hsum : c₀ + lam + ν + lam ≤ (c₀ + 2 * c₂ + 2 * cc + 3) * ν := by
    have e : (c₀ + 2 * c₂ + 2 * cc + 3) * ν =
        c₀ * ν + 2 * (c₂ * ν) + 2 * (ν * (cc + 1)) + ν := by ring
    have h1 : c₀ ≤ c₀ * ν := Nat.le_mul_of_pos_right _ hνpos
    have h2 : c₂ ≤ c₂ * ν := Nat.le_mul_of_pos_right _ hνpos
    omega
  have h2 : ((c₀ + lam + ν + lam : ℕ) : ℝ) ≤ ((c₀ + 2 * c₂ + 2 * cc + 3 : ℕ) : ℝ) * ν := by
    exact_mod_cast hsum
  generalize ((c₀ + 2 * c₂ + 2 * cc + 3 : ℕ) : ℝ) = C3 at h2 hA
  have hC3 : 0 ≤ C3 * ν := le_trans (Nat.cast_nonneg _) h2
  have h1 : (2 : ℝ) + ((c₀ + lam + ν + lam : ℕ) : ℝ) * (W : ℝ) ≤ n := by
    have a1 : ((c₀ + lam + ν + lam : ℕ) : ℝ) * (W : ℝ) ≤ C3 * ν * (W : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    have a2 : C3 * ν * (W : ℝ) ≤ C3 * ν * (3 * (s : ℝ) ^ 2 *
        (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left hW hC3
    have hpos : 0 ≤ 3 * (s : ℝ) ^ 2 * (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2)) := by
      positivity
    have hC3' : 0 ≤ C3 := by
      by_contra hneg
      push Not at hneg
      have : C3 * ν < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hνpos)
      linarith
    have a3 : C3 * ν * (3 * (s : ℝ) ^ 2 *
        (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2))) ≤
        C3 * (2 * Real.logb 2 n) * (3 * (s : ℝ) ^ 2 *
        (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hνR hC3') hpos
    have a4 : C3 * (2 * Real.logb 2 n) * (3 * (s : ℝ) ^ 2 *
        (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2))) =
        (6 * C3 * (s : ℝ) ^ 2) *
        (Real.logb 2 n * (n : ℝ) ^ (2 * kappa s * Real.logb 2 (3 * (s : ℝ) ^ 2))) := by ring
    linarith
  exact_mod_cast h1

/-- The theorem for one `n` that satisfies the two asymptotic conditions `hB` and `hA`. -/
theorem main_at {S : Type*} [Monoid S] [Fintype S] {t q : ℕ} (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hS : ∀ x : S, x ^ (t + q) = x ^ t) (c : ℝ) (n : ℕ) (hn2 : 2 ≤ n)
    (hB : (2 * t + 2 : ℝ) ≤ (n : ℝ) ^ (c - 2))
    (hA : 2 + (6 * ((Nat.clog 2 (36 * t * q) + 2 * Nat.clog 2 (9 * t) + 2 * ⌈c⌉₊ + 3 : ℕ) : ℝ) *
        (Fintype.card S : ℝ) ^ 2) *
        (Real.logb 2 n * (n : ℝ) ^ (2 * kappa (Fintype.card S) *
          Real.logb 2 (3 * (Fintype.card S : ℝ) ^ 2))) ≤ n)
    (P : List ((Fin n → Bool) × (Bool → S)))
    (hP : (P.length : ℝ) ≤ kappa (Fintype.card S) * 2 ^ n * Real.logb 2 n) :
    ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
      2 * (n : ℝ) ^ c < complexity Xu ∧ progVal P Xv = progVal P Xu := by
  have hs1 : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨1⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨l, G, hl2n, hl_pow, hG, hupper, hlower⟩ := exists_l_G ht c n hn2 hB
  have hl2 : 2 ≤ l := by omega
  -- the counting condition
  have hlam : 9 * (n * t * l) ≤ 2 ^ Nat.clog 2 (9 * (n * t * l)) :=
    Nat.le_pow_clog (by norm_num) _
  have hc0 : 36 * t * q ≤ 2 ^ Nat.clog 2 (36 * t * q) := Nat.le_pow_clog (by norm_num) _
  have hc2 : 9 * t ≤ 2 ^ Nat.clog 2 (9 * t) := Nat.le_pow_clog (by norm_num) _
  have hν : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) _
  have hlam_le : Nat.clog 2 (9 * (n * t * l)) ≤
      Nat.clog 2 (9 * t) + Nat.clog 2 n * (⌈c⌉₊ + 1) := by
    apply Nat.clog_le_of_le_pow
    calc 9 * (n * t * l) = 9 * t * (n * l) := by ring
      _ ≤ 2 ^ Nat.clog 2 (9 * t) * (n * n ^ ⌈c⌉₊) :=
          Nat.mul_le_mul hc2 (Nat.mul_le_mul_left n hl_pow)
      _ = 2 ^ Nat.clog 2 (9 * t) * n ^ (⌈c⌉₊ + 1) := by rw [pow_succ, mul_comm (n ^ _) n]
      _ ≤ 2 ^ Nat.clog 2 (9 * t) * (2 ^ Nat.clog 2 n) ^ (⌈c⌉₊ + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hν _)
      _ = 2 ^ (Nat.clog 2 (9 * t) + Nat.clog 2 n * (⌈c⌉₊ + 1)) := by rw [← pow_mul, ← pow_add]
  have hnW := grid_exponent_bound hs1 hn2 hlam_le hA
  generalize Nat.clog 2 (9 * (n * t * l)) = lam at hlam hnW
  generalize Nat.clog 2 (36 * t * q) = c₀ at hc0 hnW
  generalize Nat.clog 2 n = ν at hν hnW
  have hcount := count_condition hn1 ht hq hl2n hG hlam
  -- the chain condition
  have hK1 : 1 ≤ ⌊2 * kappa (Fintype.card S) * Real.logb 2 n⌋₊ + 1 := by omega
  have hKgt : 2 * kappa (Fintype.card S) * Real.logb 2 n <
      ((⌊2 * kappa (Fintype.card S) * Real.logb 2 n⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  generalize ⌊2 * kappa (Fintype.card S) * Real.logb 2 n⌋₊ + 1 = K at hK1 hKgt hnW
  have hlam1 : lam + 1 ≤ 2 ^ lam := Nat.lt_two_pow_self
  have hr : 2 * t + 34 * (lam + 1) * n * t * q ≤ 2 ^ (c₀ + lam + ν) := by
    have h1 : t ≤ t * q * (lam + 1) * n := by
      calc t = t * 1 * 1 * 1 := by ring
        _ ≤ t * q * (lam + 1) * n :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left t hq) (by omega)) hn1
    calc 2 * t + 34 * (lam + 1) * n * t * q = 2 * t + 34 * (t * q * (lam + 1) * n) := by ring
      _ ≤ 36 * (t * q * (lam + 1) * n) := by omega
      _ = 36 * t * q * (lam + 1) * n := by ring
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_11
      _ ≤ 2 ^ c₀ * 2 ^ lam * 2 ^ ν := Nat.mul_le_mul (Nat.mul_le_mul hc0 hlam1) hν
      _ = 2 ^ (c₀ + lam + ν) := by rw [pow_add, pow_add]
  have hl_lam : l ≤ 2 ^ lam := by
    have : l ≤ 9 * (n * t * l) := by
      calc l = 1 * l := (one_mul l).symm
        _ ≤ 9 * (n * t) * l :=
            Nat.mul_le_mul_right l (by have := Nat.mul_pos hn1 ht; omega)
        _ = 9 * (n * t * l) := by ring
    omega
  have hE : 1 ≤ Fintype.card S ^ (K * 2) := Nat.one_le_pow _ _ hs1
  have hEF : Fintype.card S ^ (K * 2) * 3 ^ (K - 1) ≤ (3 * Fintype.card S ^ 2) ^ K := by
    rw [mul_pow, ← pow_mul, mul_comm (3 ^ K), mul_comm 2 K]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hchain : 4 * ((2 * t + 34 * (lam + 1) * n * t * q) ^ (Fintype.card S ^ (K * 2)) * l) ^
      (3 ^ (K - 1)) ≤ 2 ^ n := chain_condition hr hl_lam hE hEF hnW
  -- Step 1: the length
  have hlen : 2 * P.length < 2 ^ n * K := by
    have h1 : (2 : ℝ) * P.length < 2 ^ n * K := by
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      calc (2 : ℝ) * P.length ≤ 2 * (kappa (Fintype.card S) * 2 ^ n * Real.logb 2 n) := by
            linarith
        _ = 2 ^ n * (2 * kappa (Fintype.card S) * Real.logb 2 n) := by ring
        _ < 2 ^ n * K := mul_lt_mul_of_pos_left hKgt h2n
    exact_mod_cast h1
  obtain ⟨Xv, Xu, h1, h2, h3⟩ :=
    core hn2 P ht hS K l (34 * (lam + 1) * n * t) G hK1 hl2 hlen hchain hcount
  refine ⟨Xv, Xu, ?_, ?_, h3⟩
  · have h4 : (complexity Xv : ℝ) ≤ ((t * l * n + n : ℕ) : ℝ) := by exact_mod_cast h1
    exact h4.trans hupper
  · have h4 : ((G + 1 : ℕ) : ℝ) ≤ complexity Xu := by exact_mod_cast h2
    exact lt_of_lt_of_le hlower h4

/-- **Theorem** (side project 392). Let `S` be a finite monoid, `c > 2` and
`κ = 1 / (4 log₂ (3 |S|))`. There is `n₀` such that for every `n ≥ n₀`, every program over `S`
on the `N = 2 ^ n` inputs of a truth table, of length at most `κ N log₂ n`, takes the same value on
two truth tables `X_v`, `X_u` with `C(X_v) ≤ n ^ c` and `C(X_u) > 2 n ^ c`. -/
theorem gapMCSP_program_same_value (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 2 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → S)),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
      ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
        2 * (n : ℝ) ^ c < complexity Xu ∧ progVal P Xv = progVal P Xu := by
  obtain ⟨t, q, ht, hq, hS⟩ := exists_pow_identity S
  have hs1 : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨1⟩
  have hβ : 2 * kappa (Fintype.card S) * Real.logb 2 (3 * (Fintype.card S : ℝ) ^ 2) < 1 :=
    beta_lt_one (Fintype.card S) hs1
  have hE1 := eventually_bound _ hβ
    (6 * ((Nat.clog 2 (36 * t * q) + 2 * Nat.clog 2 (9 * t) + 2 * ⌈c⌉₊ + 3 : ℕ) : ℝ) *
      (Fintype.card S : ℝ) ^ 2) (by positivity)
  have hE2 : ∀ᶠ n : ℕ in Filter.atTop, (2 * t + 2 : ℝ) ≤ (n : ℝ) ^ (c - 2) :=
    ((tendsto_rpow_atTop (by linarith : 0 < c - 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hE1.and (hE2.and (Filter.eventually_ge_atTop 2)))
  refine ⟨n₀, fun n hn P hP => ?_⟩
  obtain ⟨hA, hB, hn2⟩ := hn₀ n hn
  exact main_at ht hq hS c n hn2 hB hA P hP

/-- The theorem in the form of PROOF.md: `C(X_v) ≤ n ^ c` and `C(X_u) ≥ 2 n ^ c`. -/
theorem gapMCSP_program_lower_bound (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 2 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → S)),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
      ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
        2 * (n : ℝ) ^ c ≤ complexity Xu ∧ progVal P Xv = progVal P Xu := by
  obtain ⟨n₀, h⟩ := gapMCSP_program_same_value S c hc
  refine ⟨n₀, fun n hn P hP => ?_⟩
  obtain ⟨Xv, Xu, h1, h2, h3⟩ := h n hn P hP
  exact ⟨Xv, Xu, h1, h2.le, h3⟩

/-- No program of length at most `κ N log₂ n` over `S` with an accepting set decides the gap
problem `MCSP[n ^ c, 2 n ^ c]`: accept every table of complexity at most `n ^ c`, reject every
table of complexity at least `2 n ^ c`. -/
theorem no_program_decides_gapMCSP (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 2 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : List ((Fin n → Bool) × (Bool → S))) (Acc : Set S),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
      ¬ ((∀ X : (Fin n → Bool) → Bool, (complexity X : ℝ) ≤ (n : ℝ) ^ c → progVal P X ∈ Acc) ∧
        (∀ X : (Fin n → Bool) → Bool, 2 * (n : ℝ) ^ c ≤ complexity X → progVal P X ∉ Acc)) := by
  obtain ⟨n₀, h⟩ := gapMCSP_program_lower_bound S c hc
  refine ⟨n₀, fun n hn P Acc hP hdec => ?_⟩
  obtain ⟨Xv, Xu, h1, h2, h3⟩ := h n hn P hP
  exact hdec.2 Xu h2 (h3 ▸ hdec.1 Xv h1)

end Main

section Variants

/-- The theorem for programs whose input positions are numbered `0, …, 2 ^ n - 1`, for any
numbering `idx` of the points of the cube: a truth table is then a string `Y : Fin (2 ^ n) → Bool`
and its complexity is that of the function `x ↦ Y (idx⁻¹ x)`. -/
theorem gapMCSP_program_lower_bound_fin (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 2 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (idx : Fin (2 ^ n) ≃ (Fin n → Bool))
      (P : List (Fin (2 ^ n) × (Bool → S))),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
      ∃ Yv Yu : Fin (2 ^ n) → Bool,
        (complexity (fun x => Yv (idx.symm x)) : ℝ) ≤ (n : ℝ) ^ c ∧
        2 * (n : ℝ) ^ c ≤ complexity (fun x => Yu (idx.symm x)) ∧ progVal P Yv = progVal P Yu := by
  obtain ⟨n₀, h⟩ := gapMCSP_program_lower_bound S c hc
  refine ⟨n₀, fun n hn idx P hP => ?_⟩
  obtain ⟨Xv, Xu, h1, h2, h3⟩ := h n hn (P.map (fun ins => (idx ins.1, ins.2)))
    (by simpa using hP)
  have hval : ∀ X : (Fin n → Bool) → Bool,
      progVal (P.map (fun ins => (idx ins.1, ins.2))) X = progVal P (fun i => X (idx i)) := by
    intro X
    simp [progVal, List.map_map, Function.comp_def]
  refine ⟨fun i => Xv (idx i), fun i => Xu (idx i), ?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h2
  · rw [← hval, ← hval, h3]

end Variants

/-! ### The shorter proof of PROOF.md's Remark: a hard subset, every `c > 1`

Instead of random block contents and a union bound over chains, fix once a set `R` of positions
such that every table with at least `W` ones, all inside `R`, has no circuit with at most `G`
gates. Then blocks of length 1 suffice. -/

section Embedding

/-- By complement symmetry, at most half of the subsets (given by indicator functions `ω`) meet
`J` in fewer than half of its points. -/
theorem card_small_half {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    2 * (univ.filter (fun ω : ι → Bool =>
      2 * (J.filter (fun x => ω x = true)).card < J.card)).card ≤ Fintype.card (ι → Bool) := by
  classical
  have hinj : (univ.filter (fun ω : ι → Bool =>
      2 * (J.filter (fun x => ω x = true)).card < J.card)).card ≤
      (univ.filter (fun ω : ι → Bool =>
        2 * (J.filter (fun x => ω x = true)).card < J.card))ᶜ.card := by
    apply Finset.card_le_card_of_injOn (fun ω x => !ω x)
    · intro ω hω
      have hω' : 2 * (J.filter (fun x => ω x = true)).card < J.card := by
        simpa using hω
      have hsplit := Finset.card_filter_add_card_filter_not (s := J) (fun x => ω x = true)
      have e : J.filter (fun x => (!ω x) = true) = J.filter (fun x => ¬ ω x = true) := by
        ext x
        simp
      simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, mem_filter, mem_univ,
        true_and, not_lt, e]
      omega
    · intro ω _ ω' _ h
      funext x
      have := congrFun h x
      simpa using this
  have := Finset.card_add_card_compl (univ.filter (fun ω : ι → Bool =>
      2 * (J.filter (fun x => ω x = true)).card < J.card))
  omega

/-- At most `2 ^ (|D| - |C|)` subsets of `D` (as indicator functions) contain `C`. -/
theorem card_supersets_le {D : Type*} [Fintype D] [DecidableEq D] (C : Finset D) :
    (univ.filter (fun ω : D → Bool => ∀ d ∈ C, ω d = true)).card ≤
      2 ^ (Fintype.card D - C.card) := by
  classical
  have h := card_fibre_le (fun (ω : D → Bool) (d : {d // d ∈ C}) => ω d.1) C
    (fun ω ω' h d hd => congrFun h ⟨d, hd⟩) (fun _ => true)
  refine le_trans (Finset.card_le_card ?_) h
  intro ω hω
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  funext d
  exact hω d.1 d.2

/-- Claim (R) of the Remark, by counting: if `2 · #circuits(≤ G gates) < 2 ^ W`, then `J` has a
subset `R` with at least half of its points such that no table with at least `W` ones, all in
`R`, is computed by a circuit with at most `G` gates. -/
theorem exists_hard_subset {n : ℕ} (J : Finset (Fin n → Bool)) (G W : ℕ)
    (hW : 2 * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) < 2 ^ W) :
    ∃ R : Finset (Fin n → Bool), R ⊆ J ∧ J.card ≤ 2 * R.card ∧
      ∀ X : (Fin n → Bool) → Bool, (∀ x, X x = true → x ∈ R) →
        W ≤ (univ.filter (fun x => X x = true)).card → X ∉ tablesAtMost G n := by
  classical
  by_contra hcon
  have hcon' : ∀ R : Finset (Fin n → Bool), R ⊆ J → J.card ≤ 2 * R.card →
      ∃ X : (Fin n → Bool) → Bool, (∀ x, X x = true → x ∈ R) ∧
        W ≤ (univ.filter (fun x => X x = true)).card ∧ X ∈ tablesAtMost G n := by
    intro R hR hcard
    by_contra hne
    apply hcon
    refine ⟨R, hR, hcard, fun X h1 h2 h3 => hne ⟨X, h1, h2, h3⟩⟩
  have hcover : (univ : Finset ((Fin n → Bool) → Bool)) ⊆
      univ.filter (fun ω : (Fin n → Bool) → Bool =>
        2 * (J.filter (fun x => ω x = true)).card < J.card) ∪
      ((tablesAtMost G n).filter
        (fun f => W ≤ (univ.filter (fun x => f x = true)).card)).biUnion
        (fun f => univ.filter (fun ω : (Fin n → Bool) → Bool =>
          ∀ x ∈ univ.filter (fun x => f x = true), ω x = true)) := by
    intro ω _
    by_cases h1 : 2 * (J.filter (fun x => ω x = true)).card < J.card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
    · obtain ⟨X, hsupp, hWX, hmem⟩ :=
        hcon' (J.filter (fun x => ω x = true)) (filter_subset _ _) (by omega)
      apply mem_union_right
      rw [mem_biUnion]
      refine ⟨X, mem_filter.mpr ⟨hmem, hWX⟩, mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩⟩
      exact (mem_filter.mp (hsupp x (mem_filter.mp hx).2)).2
  have h1 := card_small_half J
  have h2 : (((tablesAtMost G n).filter
        (fun f => W ≤ (univ.filter (fun x => f x = true)).card)).biUnion
        (fun f => univ.filter (fun ω : (Fin n → Bool) → Bool =>
          ∀ x ∈ univ.filter (fun x => f x = true), ω x = true))).card * 2 ^ W ≤
      ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) * 2 ^ Fintype.card (Fin n → Bool) := by
    calc _ ≤ (∑ f ∈ (tablesAtMost G n).filter
              (fun f => W ≤ (univ.filter (fun x => f x = true)).card),
            (univ.filter (fun ω : (Fin n → Bool) → Bool =>
              ∀ x ∈ univ.filter (fun x => f x = true), ω x = true)).card) * 2 ^ W :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ f ∈ (tablesAtMost G n).filter
              (fun f => W ≤ (univ.filter (fun x => f x = true)).card),
            (univ.filter (fun ω : (Fin n → Bool) → Bool =>
              ∀ x ∈ univ.filter (fun x => f x = true), ω x = true)).card * 2 ^ W :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _f ∈ (tablesAtMost G n).filter
              (fun f => W ≤ (univ.filter (fun x => f x = true)).card),
            2 ^ Fintype.card (Fin n → Bool) := by
          apply Finset.sum_le_sum
          intro f hf
          have hWf : W ≤ (univ.filter (fun x => f x = true)).card := (mem_filter.mp hf).2
          have hle : (univ.filter (fun x => f x = true)).card ≤ Fintype.card (Fin n → Bool) :=
            Finset.card_le_univ _
          calc _ ≤ 2 ^ (Fintype.card (Fin n → Bool) - (univ.filter (fun x => f x = true)).card) *
                2 ^ W := Nat.mul_le_mul_right _ (card_supersets_le _)
            _ ≤ 2 ^ (Fintype.card (Fin n → Bool) - (univ.filter (fun x => f x = true)).card) *
                2 ^ (univ.filter (fun x => f x = true)).card :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hWf)
            _ = 2 ^ Fintype.card (Fin n → Bool) := by
                rw [← pow_add, Nat.sub_add_cancel hle]
      _ = ((tablesAtMost G n).filter
              (fun f => W ≤ (univ.filter (fun x => f x = true)).card)).card *
            2 ^ Fintype.card (Fin n → Bool) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _
          ((Finset.card_filter_le _ _).trans (card_tablesAtMost_le G n))
  have h3 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hΩ : (univ : Finset ((Fin n → Bool) → Bool)).card =
      2 ^ Fintype.card (Fin n → Bool) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hΩ' : Fintype.card ((Fin n → Bool) → Bool) = 2 ^ Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]
  rw [hΩ] at h3
  rw [hΩ'] at h1
  have hpos : 0 < 2 ^ Fintype.card (Fin n → Bool) := by positivity
  generalize 2 ^ Fintype.card (Fin n → Bool) = Ωc at h1 h2 h3 hpos
  generalize (univ.filter (fun ω : (Fin n → Bool) → Bool =>
      2 * (J.filter (fun x => ω x = true)).card < J.card)).card = b1 at h1 h3
  generalize (((tablesAtMost G n).filter
        (fun f => W ≤ (univ.filter (fun x => f x = true)).card)).biUnion
        (fun f => univ.filter (fun ω : (Fin n → Bool) → Bool =>
          ∀ x ∈ univ.filter (fun x => f x = true), ω x = true))).card = b2 at h2 h3
  have h4 : Ωc ≤ 2 * b2 := by omega
  have h5 : Ωc * 2 ^ W ≤ 2 * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) * Ωc := by
    calc Ωc * 2 ^ W ≤ 2 * b2 * 2 ^ W := Nat.mul_le_mul_right _ h4
      _ = 2 * (b2 * 2 ^ W) := by ring
      _ ≤ 2 * (((G + 1) * (3 * ((G + n) * (G + n))) ^ G) * Ωc) := Nat.mul_le_mul_left 2 h2
      _ = 2 * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) * Ωc := by ring
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_12
  have h6 : 2 * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) * Ωc < 2 ^ W * Ωc :=
    Nat.mul_lt_mul_of_pos_right hW hpos
  have h7 : Ωc * 2 ^ W = 2 ^ W * Ωc := Nat.mul_comm _ _
  omega

end Embedding

section EmbeddingCore

/-- The combinatorial core of the shorter proof: blocks of length 1 on a hard subset. -/
theorem core_embed {S : Type*} [Monoid S] [Fintype S] {n : ℕ} (hn : 2 ≤ n)
    (P : List ((Fin n → Bool) × (Bool → S))) {t q : ℕ} (ht : 1 ≤ t)
    (hS : ∀ x : S, x ^ (t + q) = x ^ t) (K m G : ℕ) (hK : 1 ≤ K)
    (hlen : 2 * P.length < 2 ^ n * K)
    (hchain : 8 * ((2 * t + m * q) ^ (Fintype.card S ^ (K * 2))) ^ (3 ^ (K - 1)) ≤ 2 ^ n)
    (hW : 2 * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) < 2 ^ (t + m * q)) :
    ∃ Xv Xu : (Fin n → Bool) → Bool, complexity Xv ≤ t * n + n ∧ G < complexity Xu ∧
      progVal P Xv = progVal P Xu := by
  classical
  have hcardι : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hJ := few_reads (rd P) P.length K (by rw [hcardι]; exact hlen)
  rw [hcardι] at hJ
  obtain ⟨R, hRJ, hRcard, hhard⟩ := exists_hard_subset
    (univ.filter (fun x => occ (rd P) (range P.length) x ≤ K)) G (t + m * q) hW
  obtain ⟨L, e, j, c, dir, he, heR, hRL, -, hjK, hc0, hcj, hcm, hmono⟩ :=
    sweep_lemma K hK (rd P) P.length R (fun x hx => (mem_filter.mp (hRJ hx)).2)
  have hY : (2 * t + m * q) ^ (Fintype.card S ^ (K * 2)) ≤ L := by
    by_contra hcon
    push Not at hcon
    have h1 : (L + 1) ^ (3 ^ (K - 1)) ≤
        ((2 * t + m * q) ^ (Fintype.card S ^ (K * 2))) ^ (3 ^ (K - 1)) :=
      Nat.pow_le_pow_left (by omega) _
    omega
  obtain ⟨a, ha, hval⟩ := exists_chain_same P e he j c dir hc0 hcj hcm hmono hjK (l := 1)
    (by norm_num) ht hS m (fun _ _ => true) (n' := L + 1) (by omega)
  have hg := chainN_lt ha
  have hgr : chainN a (2 * t + m * q) ≤ L := by
    rw [chainN_of_lt a (by omega)]
    have := (a ⟨2 * t + m * q, by omega⟩).isLt
    omega
  have hlt : ∀ k, k < 2 * t + m * q → chainN a k < L := fun k hk =>
    lt_of_lt_of_le (chain_lt hg k _ hk le_rfl) hgr
  refine ⟨tab e 1 (cellsOf (chainN a) (2 * t + m * q) (wV t)) (fun _ _ => true),
    tab e 1 (cellsOf (chainN a) (2 * t + m * q) (wU t m q)) (fun _ _ => true), ?_, ?_,
    hval.symm⟩
  · have hsupp : ∀ x, tab e 1 (cellsOf (chainN a) (2 * t + m * q) (wV t)) (fun _ _ => true) x =
        true → x ∈ (range t).image (fun k =>
          if hh : chainN a k < L then e ⟨chainN a k, hh⟩ else default) := by
      intro x hx
      obtain ⟨a', rfl, hcell, -⟩ := (tab_true_iff _ _ _ _ _).mp hx
      obtain ⟨k, -, hwk, hgk⟩ := (cellsOf_true_iff _ _ _ _).mp hcell
      have hkt : k < t := by simpa [wV] using hwk
      have hidx : chainN a k = a'.val := by rw [hgk, Nat.div_one]
      refine Finset.mem_image.mpr ⟨k, mem_range.mpr hkt, ?_⟩
      have hh : chainN a k < L := by rw [hidx]; exact a'.isLt
      simp only [hh, ↓reduceDIte]
      congr 1
      exact Fin.ext hidx
    have hcardF : ((range t).image (fun k =>
        if hh : chainN a k < L then e ⟨chainN a k, hh⟩ else default)).card ≤ t :=
      (Finset.card_image_le).trans (by simp)
    exact (complexity_le_of_support hn _ _ hsupp).trans
      (by have := Nat.mul_le_mul_right n hcardF; omega)
  · apply lt_complexity_of_notMem (by omega)
    apply hhard
    · intro x hx
      obtain ⟨a', rfl, -, -⟩ := (tab_true_iff _ _ _ _ _).mp hx
      exact heR a'
    · have hinj : Function.Injective (fun k : Fin (t + m * q) =>
          e ⟨chainN a k.val, hlt k.val (by omega)⟩) := by
        intro k k' hkk
        have hv : chainN a k.val = chainN a k'.val := congrArg Fin.val (he hkk)
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · have := chain_lt hg k.val k'.val h (by omega)
          omega
        · have := chain_lt hg k'.val k.val h (by omega)
          omega
      calc t + m * q = (univ : Finset (Fin (t + m * q))).card := by simp
        _ = (univ.image (fun k : Fin (t + m * q) =>
              e ⟨chainN a k.val, hlt k.val (by omega)⟩)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card (by
            intro x hx
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            rw [tab_apply he]
            simp only [Nat.div_one, Bool.and_true]
            exact (cellsOf_true_iff _ _ _ _).mpr ⟨k.val, by omega, by simp [wU], rfl⟩)

/-- The counting condition of the shorter proof, with `m = 1 + lam + (2 lam + 2) G`. -/
theorem embed_count_condition {n t q G lam : ℕ} (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hlam : G + n + 1 ≤ 2 ^ lam) :
    2 * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) <
      2 ^ (t + (1 + lam + (2 * lam + 2) * G) * q) := by
  have hG1 : G + 1 ≤ 2 ^ lam := by omega
  have hGn : G + n ≤ 2 ^ lam := by omega
  have h3 : 3 * ((G + n) * (G + n)) ≤ 2 ^ (2 * lam + 2) := by
    have : (G + n) * (G + n) ≤ 2 ^ lam * 2 ^ lam := Nat.mul_le_mul hGn hGn
    have e : 2 ^ (2 * lam + 2) = 4 * (2 ^ lam * 2 ^ lam) := by
      rw [pow_add, two_mul, pow_add]
      ring
    omega
  have h4 : (3 * ((G + n) * (G + n))) ^ G ≤ 2 ^ ((2 * lam + 2) * G) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h3 G
  have h5 : 2 * ((G + 1) * (3 * ((G + n) * (G + n))) ^ G) ≤
      2 ^ (1 + lam + (2 * lam + 2) * G) := by
    have e0 : 2 ^ (1 + lam + (2 * lam + 2) * G) = 2 * (2 ^ lam * 2 ^ ((2 * lam + 2) * G)) := by
      rw [pow_add, pow_add, pow_one, mul_assoc]
    rw [e0]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hG1 h4)
  refine lt_of_le_of_lt h5 (Nat.pow_lt_pow_right (by norm_num) ?_)
  have : (1 + lam + (2 * lam + 2) * G) * 1 ≤ (1 + lam + (2 * lam + 2) * G) * q :=
    Nat.mul_le_mul_left _ hq
  omega

/-- The length `r = 2t + mq` of the words is at most a power of two that is polynomial in the
gate bound. -/
theorem embed_r_bound {t q G lam c₀ : ℕ} (hc0 : 2 * t + q ≤ 2 ^ c₀) (hG1 : G + 1 ≤ 2 ^ lam) :
    2 * t + (1 + lam + (2 * lam + 2) * G) * q ≤ 2 ^ (c₀ + 2 * lam + 2) := by
  have hlam1 : lam + 1 ≤ 2 ^ lam := Nat.lt_two_pow_self
  have hm : 1 + lam + (2 * lam + 2) * G ≤ 2 ^ (2 * lam + 2) := by
    have e : 2 ^ (2 * lam + 2) = 4 * 2 ^ lam * 2 ^ lam := by
      rw [pow_add, two_mul, pow_add]
      ring
    have h1 : 1 + lam + (2 * lam + 2) * G ≤ (2 * lam + 3) * (G + 1) := by
      have e1 : (2 * lam + 3) * (G + 1) = (2 * lam + 2) * G + G + (2 * lam + 3) := by ring
      omega
    have h2 : (2 * lam + 3) * (G + 1) ≤ 4 * 2 ^ lam * 2 ^ lam :=
      Nat.mul_le_mul (by omega) hG1
    omega
  have hpos : 1 ≤ 2 ^ (2 * lam + 2) := Nat.one_le_two_pow
  calc 2 * t + (1 + lam + (2 * lam + 2) * G) * q
      ≤ 2 * t * 2 ^ (2 * lam + 2) + 2 ^ (2 * lam + 2) * q :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hpos) (Nat.mul_le_mul_right q hm)
    _ = (2 * t + q) * 2 ^ (2 * lam + 2) := by ring
    _ ≤ 2 ^ c₀ * 2 ^ (2 * lam + 2) := Nat.mul_le_mul_right _ hc0
    _ = 2 ^ (c₀ + 2 * lam + 2) := by rw [← pow_add, add_assoc]

/-- The shorter proof for one `n` that satisfies the asymptotic conditions. -/
theorem main_embed_at {S : Type*} [Monoid S] [Fintype S] {t q : ℕ} (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hS : ∀ x : S, x ^ (t + q) = x ^ t) (c A c' : ℝ) (n : ℕ) (hn2 : 2 ≤ n)
    (hB1 : (t + 1 : ℝ) ≤ (n : ℝ) ^ (c - 1)) (hB2 : A ≤ n)
    (hA : 2 + (6 * ((Nat.clog 2 (2 * t + q) + 3 + 2 * 2 + 2 * ⌈c'⌉₊ + 3 : ℕ) : ℝ) *
        (Fintype.card S : ℝ) ^ 2) *
        (Real.logb 2 n * (n : ℝ) ^ (2 * kappa (Fintype.card S) *
          Real.logb 2 (3 * (Fintype.card S : ℝ) ^ 2))) ≤ n)
    (P : List ((Fin n → Bool) × (Bool → S)))
    (hP : (P.length : ℝ) ≤ kappa (Fintype.card S) * 2 ^ n * Real.logb 2 n) :
    ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
      A * (n : ℝ) ^ c' < complexity Xu ∧ progVal P Xv = progVal P Xu := by
  have hs1 : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨1⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  -- the gate bound
  have hGlt : A * (n : ℝ) ^ c' < ((⌊A * (n : ℝ) ^ c'⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hGle : ⌊A * (n : ℝ) ^ c'⌋₊ ≤ n ^ (⌈c'⌉₊ + 1) := by
    have h1 : A * (n : ℝ) ^ c' ≤ ((n ^ (⌈c'⌉₊ + 1) : ℕ) : ℝ) := by
      push_cast
      calc A * (n : ℝ) ^ c' ≤ n * (n : ℝ) ^ c' :=
            mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg hnpos.le _)
        _ ≤ n * (n : ℝ) ^ ((⌈c'⌉₊ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hnR (Nat.le_ceil c')) hnpos.le
        _ = (n : ℝ) ^ (⌈c'⌉₊ + 1) := by
            rw [Real.rpow_natCast, pow_succ]
            ring
    have h2 := Nat.floor_le_floor h1
    rwa [Nat.floor_natCast] at h2
  generalize ⌊A * (n : ℝ) ^ c'⌋₊ = G at hGlt hGle
  have hlam : G + n + 1 ≤ 2 ^ Nat.clog 2 (G + n + 1) := Nat.le_pow_clog (by norm_num) _
  have hν : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) _
  have hc0 : 2 * t + q ≤ 2 ^ Nat.clog 2 (2 * t + q) := Nat.le_pow_clog (by norm_num) _
  have hlam_le : Nat.clog 2 (G + n + 1) ≤ 2 + Nat.clog 2 n * (⌈c'⌉₊ + 1) := by
    apply Nat.clog_le_of_le_pow
    have h1 : n ≤ n ^ (⌈c'⌉₊ + 1) := Nat.le_self_pow (by omega) n
    have h2 : 1 ≤ n ^ (⌈c'⌉₊ + 1) := Nat.one_le_pow _ _ hn1
    calc G + n + 1 ≤ 4 * n ^ (⌈c'⌉₊ + 1) := by omega
      _ ≤ 4 * (2 ^ Nat.clog 2 n) ^ (⌈c'⌉₊ + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hν _)
      _ = 2 ^ (2 + Nat.clog 2 n * (⌈c'⌉₊ + 1)) := by
          rw [← pow_mul, pow_add]
          norm_num
  have hnW := grid_exponent_bound hs1 hn2 (c₀ := Nat.clog 2 (2 * t + q) + 3) hlam_le hA
  generalize Nat.clog 2 (G + n + 1) = lam at hlam hnW
  generalize Nat.clog 2 (2 * t + q) = c₀ at hc0 hnW
  generalize Nat.clog 2 n = ν at hν hnW
  have hWc := embed_count_condition (n := n) ht hq hlam
  have hr := embed_r_bound (t := t) (q := q) (c₀ := c₀) hc0 (by omega : G + 1 ≤ 2 ^ lam)
  -- the chain condition
  have hK1 : 1 ≤ ⌊2 * kappa (Fintype.card S) * Real.logb 2 n⌋₊ + 1 := by omega
  have hKgt : 2 * kappa (Fintype.card S) * Real.logb 2 n <
      ((⌊2 * kappa (Fintype.card S) * Real.logb 2 n⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  generalize ⌊2 * kappa (Fintype.card S) * Real.logb 2 n⌋₊ + 1 = K at hK1 hKgt hnW
  have hE : 1 ≤ Fintype.card S ^ (K * 2) := Nat.one_le_pow _ _ hs1
  have hEF : Fintype.card S ^ (K * 2) * 3 ^ (K - 1) ≤ (3 * Fintype.card S ^ 2) ^ K := by
    rw [mul_pow, ← pow_mul, mul_comm (3 ^ K), mul_comm 2 K]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hnW' : 2 + (c₀ + 2 * lam + 2 + 1) * (3 * Fintype.card S ^ 2) ^ K ≤ n := by
    have : (c₀ + 2 * lam + 2 + 1) * (3 * Fintype.card S ^ 2) ^ K ≤
        (c₀ + 3 + lam + ν + lam) * (3 * Fintype.card S ^ 2) ^ K :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hchain4 := chain_condition (l := 2) (lam := 1) hr (by norm_num) hE hEF hnW'
  have hchain : 8 * ((2 * t + (1 + lam + (2 * lam + 2) * G) * q) ^
      (Fintype.card S ^ (K * 2))) ^ (3 ^ (K - 1)) ≤ 2 ^ n := by
    have hF : 2 ≤ 2 ^ 3 ^ (K - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ 3 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
    rw [mul_pow] at hchain4
    calc 8 * ((2 * t + (1 + lam + (2 * lam + 2) * G) * q) ^
          (Fintype.card S ^ (K * 2))) ^ (3 ^ (K - 1))
        = 4 * (((2 * t + (1 + lam + (2 * lam + 2) * G) * q) ^
          (Fintype.card S ^ (K * 2))) ^ (3 ^ (K - 1)) * 2) := by ring
      _ ≤ 4 * (((2 * t + (1 + lam + (2 * lam + 2) * G) * q) ^
          (Fintype.card S ^ (K * 2))) ^ (3 ^ (K - 1)) * 2 ^ 3 ^ (K - 1)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hF)
      _ ≤ 2 ^ n := hchain4
  have hlen : 2 * P.length < 2 ^ n * K := by
    have h1 : (2 : ℝ) * P.length < 2 ^ n * K := by
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      calc (2 : ℝ) * P.length ≤ 2 * (kappa (Fintype.card S) * 2 ^ n * Real.logb 2 n) := by
            linarith
        _ = 2 ^ n * (2 * kappa (Fintype.card S) * Real.logb 2 n) := by ring
        _ < 2 ^ n * K := mul_lt_mul_of_pos_left hKgt h2n
    exact_mod_cast h1
  obtain ⟨Xv, Xu, h1, h2, h3⟩ :=
    core_embed hn2 P ht hS K (1 + lam + (2 * lam + 2) * G) G hK1 hlen hchain hWc
  refine ⟨Xv, Xu, ?_, ?_, h3⟩
  · have h4 : (complexity Xv : ℝ) ≤ ((t * n + n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h4
    have hpowc : (n : ℝ) ^ c = (n : ℝ) ^ (c - 1) * n := by
      have : c = (c - 1) + 1 := by ring
      conv_lhs => rw [this]
      rw [Real.rpow_add hnpos, Real.rpow_one]
    rw [hpowc]
    have h5 : ((t : ℝ) + 1) * n ≤ (n : ℝ) ^ (c - 1) * n :=
      mul_le_mul_of_nonneg_right hB1 hnpos.le
    linarith
  · have h4 : ((G + 1 : ℕ) : ℝ) ≤ complexity Xu := by exact_mod_cast h2
    exact lt_of_lt_of_le hGlt h4

/-- **Theorem'** (PROOF.md, Remark), in its general form: let `S` be a finite monoid, `c > 1`,
and `A`, `c'` any reals. For all large `n`, every program over `S` of length at most `κ N log₂ n`
takes the same value on a truth table of complexity at most `n ^ c` and on one of complexity
above `A n ^ c'`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_13
theorem gapMCSP_program_general (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 1 < c)
    (A c' : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → S)),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
      ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
        A * (n : ℝ) ^ c' < complexity Xu ∧ progVal P Xv = progVal P Xu := by
  obtain ⟨t, q, ht, hq, hS⟩ := exists_pow_identity S
  have hs1 : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨1⟩
  have hβ : 2 * kappa (Fintype.card S) * Real.logb 2 (3 * (Fintype.card S : ℝ) ^ 2) < 1 :=
    beta_lt_one (Fintype.card S) hs1
  have hE1 := eventually_bound _ hβ
    (6 * ((Nat.clog 2 (2 * t + q) + 3 + 2 * 2 + 2 * ⌈c'⌉₊ + 3 : ℕ) : ℝ) *
      (Fintype.card S : ℝ) ^ 2) (by positivity)
  have hE2 : ∀ᶠ n : ℕ in Filter.atTop, (t + 1 : ℝ) ≤ (n : ℝ) ^ (c - 1) :=
    ((tendsto_rpow_atTop (by linarith : 0 < c - 1)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hE3 : ∀ᶠ n : ℕ in Filter.atTop, A ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop A
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (hE1.and (hE2.and (hE3.and (Filter.eventually_ge_atTop 2))))
  refine ⟨n₀, fun n hn P hP => ?_⟩
  obtain ⟨hA, hB1, hB2, hn2⟩ := hn₀ n hn
  exact main_embed_at ht hq hS c A c' n hn2 hB1 hB2 hA P hP

/-- Theorem' of the Remark: the theorem for every `c > 1`. -/
theorem gapMCSP_program_lower_bound_of_one_lt (S : Type*) [Monoid S] [Fintype S] (c : ℝ)
    (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → S)),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
      ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
        2 * (n : ℝ) ^ c ≤ complexity Xu ∧ progVal P Xv = progVal P Xu := by
  obtain ⟨n₀, h⟩ := gapMCSP_program_general S c hc 2 c
  refine ⟨n₀, fun n hn P hP => ?_⟩
  obtain ⟨Xv, Xu, h1, h2, h3⟩ := h n hn P hP
  exact ⟨Xv, Xu, h1, h2.le, h3⟩

/-- Exact MCSP at the threshold `n ^ c`, `c > 1`: no program of length at most `κ N log₂ n` over
`S` with an accepting set accepts exactly the truth tables of complexity at most `n ^ c`. -/
theorem no_program_decides_MCSP (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : List ((Fin n → Bool) × (Bool → S))) (Acc : Set S),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
      ¬ ∀ X : (Fin n → Bool) → Bool, progVal P X ∈ Acc ↔ (complexity X : ℝ) ≤ (n : ℝ) ^ c := by
  obtain ⟨n₀, h⟩ := gapMCSP_program_general S c hc 1 c
  refine ⟨n₀, fun n hn P Acc hP hdec => ?_⟩
  obtain ⟨Xv, Xu, h1, h2, h3⟩ := h n hn P hP
  have h4 : progVal P Xu ∈ Acc := h3 ▸ (hdec Xv).mpr h1
  have h5 := (hdec Xu).mp h4
  linarith

end EmbeddingCore

/-! ### Corollary 1: branching programs of bounded width -/

section BranchingPrograms

/-- The transition map of an oblivious branching program with state set `σ` on the input `X`: the
levels `(i, f)` are applied in order, the level `(i, f)` moving the state by the map `f (X i)`. -/
def bpMap {ι σ : Type*} (P : List (ι × (Bool → σ → σ))) (X : ι → Bool) : σ → σ :=
  P.foldl (fun acc ins => ins.2 (X ins.1) ∘ acc) id

/-- A map of `σ` as an element of the monoid `Function.End σ` (composition). -/
def toEnd {σ : Type*} (f : σ → σ) : Function.End σ := f

/-- A branching program is a program over the monoid of maps of its state set, read in the
opposite order. -/
theorem bpMap_eq_progVal {ι σ : Type*} (P : List (ι × (Bool → σ → σ))) (X : ι → Bool) :
    toEnd (bpMap P X) =
      progVal (P.reverse.map (fun ins => (ins.1, fun b => toEnd (ins.2 b)))) X := by
  have key : ∀ (P : List (ι × (Bool → σ → σ))) (a : σ → σ),
      toEnd (P.foldl (fun acc ins => ins.2 (X ins.1) ∘ acc) a) =
        progVal (P.reverse.map (fun ins => (ins.1, fun b => toEnd (ins.2 b)))) X * toEnd a := by
    intro P
    induction P with
    | nil =>
      intro a
      simp [progVal]
    | cons x P ih =>
      intro a
      rw [List.foldl_cons, ih]
      simp only [progVal, List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_singleton, mul_assoc]
      rfl
  have := key P id
  rwa [show toEnd (id : σ → σ) = 1 from rfl, mul_one] at this

/-- Oblivious branching programs with an arbitrary finite state set `σ`: for `c > 1` and all
large `n`, a program of length at most `N log₂ n / (4 log₂ (3 |σ| ^ |σ|))` induces the same map of
states on some table of complexity at most `n ^ c` and some table of complexity at least
`2 n ^ c`. -/
theorem gapMCSP_branching_program_lower_bound_gen (σ : Type*) [Fintype σ] [DecidableEq σ] (c : ℝ)
    (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → σ → σ)),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * (Fintype.card σ : ℝ) ^ Fintype.card σ)) *
        2 ^ n * Real.logb 2 n →
      ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
        2 * (n : ℝ) ^ c ≤ complexity Xu ∧ bpMap P Xv = bpMap P Xu := by
  let inst : Fintype (Function.End σ) := inferInstanceAs (Fintype (σ → σ))
  have hcard : Fintype.card (Function.End σ) = Fintype.card σ ^ Fintype.card σ := by
    show Fintype.card (σ → σ) = Fintype.card σ ^ Fintype.card σ
    simp
  obtain ⟨n₀, h⟩ := gapMCSP_program_lower_bound_of_one_lt (Function.End σ) c hc
  refine ⟨n₀, fun n hn P hP => ?_⟩
  obtain ⟨Xv, Xu, h1, h2, h3⟩ :=
    h n hn (P.reverse.map (fun ins => (ins.1, fun b => toEnd (ins.2 b)))) (by
      rw [hcard, List.length_map, List.length_reverse]
      push_cast
      exact hP)
  have h4 : toEnd (bpMap P Xv) = toEnd (bpMap P Xu) := by
    rw [bpMap_eq_progVal, bpMap_eq_progVal, h3]
  exact ⟨Xv, Xu, h1, h2, h4⟩

/-- Corollary 1 of PROOF.md, oblivious case: for every width `w` and `c > 1`, for all large `n`
every oblivious branching program of width `w` and length at most `N log₂ n / (4 log₂ (3 w ^ w))`
on the `N = 2 ^ n` positions of a truth table induces the same map of states on some table of
complexity at most `n ^ c` and some table of complexity at least `2 n ^ c`. -/
theorem gapMCSP_branching_program_lower_bound (w : ℕ) (c : ℝ) (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → Fin w → Fin w)),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * (w : ℝ) ^ w)) * 2 ^ n * Real.logb 2 n →
      ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
        2 * (n : ℝ) ^ c ≤ complexity Xu ∧ bpMap P Xv = bpMap P Xu := by
  have := gapMCSP_branching_program_lower_bound_gen (Fin w) c hc
  simpa using this

/-- So no such branching program, with a start state and a set of accepting states, decides the
gap problem `MCSP[n ^ c, 2 n ^ c]`. -/
theorem no_branching_program_decides_gapMCSP (w : ℕ) (c : ℝ) (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : List ((Fin n → Bool) × (Bool → Fin w → Fin w))) (start : Fin w)
      (Acc : Set (Fin w)),
      (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * (w : ℝ) ^ w)) * 2 ^ n * Real.logb 2 n →
      ¬ ((∀ X : (Fin n → Bool) → Bool, (complexity X : ℝ) ≤ (n : ℝ) ^ c →
          bpMap P X start ∈ Acc) ∧
        (∀ X : (Fin n → Bool) → Bool, 2 * (n : ℝ) ^ c ≤ complexity X →
          bpMap P X start ∉ Acc)) := by
  obtain ⟨n₀, h⟩ := gapMCSP_branching_program_lower_bound w c hc
  refine ⟨n₀, fun n hn P start Acc hP hdec => ?_⟩
  obtain ⟨Xv, Xu, h1, h2, h3⟩ := h n hn P hP
  exact hdec.2 Xu h2 (h3 ▸ hdec.1 Xv h1)

/-! #### Non-oblivious programs -/

/-- The transition map of a levelled branching program of width `w` that need not be oblivious:
in the level `(pos, next)` the node `s` reads the position `pos s` and moves to `next s b` on the
bit `b`. -/
def nbpMap {ι : Type*} {w : ℕ} (P : List ((Fin w → ι) × (Fin w → Bool → Fin w)))
    (X : ι → Bool) : Fin w → Fin w :=
  P.foldl (fun acc lv => fun s => lv.2 (acc s) (X (lv.1 (acc s)))) id

private theorem wm__gh_jkivilin_13ca31c7_13 : True := trivial

theorem bpMap_append {ι σ : Type*} (P Q : List (ι × (Bool → σ → σ))) (X : ι → Bool) :
    bpMap (P ++ Q) X = bpMap Q X ∘ bpMap P X := by
  have key : ∀ (Q : List (ι × (Bool → σ → σ))) (a : σ → σ),
      Q.foldl (fun acc ins => ins.2 (X ins.1) ∘ acc) a =
        Q.foldl (fun acc ins => ins.2 (X ins.1) ∘ acc) id ∘ a := by
    intro Q
    induction Q with
    | nil => intro a; rfl
    | cons x Q ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, ih, ih (x.2 (X x.1) ∘ id)]
      rfl
  unfold bpMap
  rw [List.foldl_append, key]

variable {ι : Type*} [Inhabited ι] {w : ℕ}

/-- The `j`-th sublevel simulating a level: states are pairs (node, done flag). The node `j`, if
not yet done, makes its move and is marked done; the sublevel `0` first clears the flag. -/
def subStep (lv : (Fin w → ι) × (Fin w → Bool → Fin w)) (j : ℕ) (b : Bool) :
    Fin w × Bool → Fin w × Bool :=
  fun st =>
    if h : j < w then
      if j = 0 then (if st.1.val = j then (lv.2 ⟨j, h⟩ b, true) else (st.1, false))
      else (if st.2 = false ∧ st.1.val = j then (lv.2 ⟨j, h⟩ b, true) else st)
    else st

/-- The position read by the `j`-th sublevel. -/
def subPos (lv : (Fin w → ι) × (Fin w → Bool → Fin w)) (j : ℕ) : ι :=
  if h : j < w then lv.1 ⟨j, h⟩ else default

/-- A level as `w` oblivious sublevels on `2w` states. -/
def oblOfLevel (lv : (Fin w → ι) × (Fin w → Bool → Fin w)) :
    List (ι × (Bool → Fin w × Bool → Fin w × Bool)) :=
  (List.range w).map (fun j => (subPos lv j, subStep lv j))

theorem bpMap_sublevels (lv : (Fin w → ι) × (Fin w → Bool → Fin w)) (X : ι → Bool)
    (s : Fin w) (fl : Bool) : ∀ k, k ≤ w →
    bpMap ((List.range k).map (fun j => (subPos lv j, subStep lv j))) X (s, fl) =
      if s.val < k then (lv.2 s (X (lv.1 s)), true) else (s, if k = 0 then fl else false) := by
  intro k
  induction k with
  | zero => intro _; simp [bpMap]
  | succ k ih =>
    intro hk
    have hkw : k < w := by omega
    rw [List.range_succ, List.map_append, bpMap_append, Function.comp_apply, ih (by omega)]
    simp only [List.map_cons, List.map_nil, bpMap, List.foldl_cons, List.foldl_nil,
      Function.comp_apply, id_eq]
    rcases lt_trichotomy s.val k with h | h | h
    · have hk0 : k ≠ 0 := by omega
      simp [subStep, hkw, hk0, h, Nat.lt_succ_of_lt h]
    · have hs : s = ⟨k, hkw⟩ := Fin.ext h
      subst hs
      by_cases hk0 : k = 0
      · subst hk0
        simp [subStep, subPos, hkw]
      · simp [subStep, subPos, hkw, hk0]
    · have h1 : ¬ s.val < k := by omega
      have h2 : ¬ s.val < k + 1 := by omega
      have h3 : s.val ≠ k := by omega
      by_cases hk0 : k = 0
      · subst hk0
        simp [subStep, hkw, h3, h2]
      · simp [subStep, hkw, hk0, h1, h2, h3]

/-- One level and its `w` sublevels do the same to the node, whatever the flag. -/
theorem bpMap_oblOfLevel (lv : (Fin w → ι) × (Fin w → Bool → Fin w)) (X : ι → Bool)
    (st : Fin w × Bool) :
    bpMap (oblOfLevel lv) X st = (lv.2 st.1 (X (lv.1 st.1)), true) := by
  obtain ⟨s, fl⟩ := st
  have := bpMap_sublevels lv X s fl w le_rfl
  simpa [oblOfLevel, s.isLt] using this

/-- A levelled program of width `w` and length `R` is simulated, on the node component, by an
oblivious program with `2w` states and length `w R`. -/
theorem nbpMap_eq (P : List ((Fin w → ι) × (Fin w → Bool → Fin w))) (X : ι → Bool) (s : Fin w)
    (fl : Bool) : (bpMap (P.flatMap oblOfLevel) X (s, fl)).1 = nbpMap P X s := by
  induction P using List.reverseRecOn with
  | nil => simp [bpMap, nbpMap]
  | append_singleton P lv ih =>
    rw [List.flatMap_append, bpMap_append, Function.comp_apply]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [bpMap_oblOfLevel, ih]
    simp [nbpMap, List.foldl_append]

theorem length_flatMap_oblOfLevel (P : List ((Fin w → ι) × (Fin w → Bool → Fin w))) :
    (P.flatMap oblOfLevel).length = w * P.length := by
  induction P with
  | nil => simp
  | cons lv P ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [oblOfLevel]
    ring

end BranchingPrograms

section NonOblivious

/-- Corollary 1 of PROOF.md, non-oblivious case: a levelled branching program of width `w` whose
nodes may read different positions within a level, with `w · length` at most
`N log₂ n / (4 log₂ (3 (2w) ^ (2w)))`, induces the same map of nodes on some table of complexity
at most `n ^ c` and some table of complexity at least `2 n ^ c` (`c > 1`, `n` large). -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp395/lean/GapMCSPFull.lean · wm__gh_jkivilin_13ca31c7_14
theorem gapMCSP_nonoblivious_bp_lower_bound (w : ℕ) (c : ℝ) (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ P : List ((Fin w → (Fin n → Bool)) × (Fin w → Bool → Fin w)),
      (w : ℝ) * P.length ≤ 1 / (4 * Real.logb 2 (3 * ((2 * w : ℕ) : ℝ) ^ (2 * w))) * 2 ^ n *
        Real.logb 2 n →
      ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
        2 * (n : ℝ) ^ c ≤ complexity Xu ∧ nbpMap P Xv = nbpMap P Xu := by
  obtain ⟨n₀, h⟩ := gapMCSP_branching_program_lower_bound_gen (Fin w × Bool) c hc
  refine ⟨n₀, fun n hn P hP => ?_⟩
  have hcard : Fintype.card (Fin w × Bool) = 2 * w := by
    simp [Fintype.card_prod, mul_comm]
  obtain ⟨Xv, Xu, h1, h2, h3⟩ := h n hn (P.flatMap oblOfLevel) (by
    rw [hcard, length_flatMap_oblOfLevel]
    push_cast
    push_cast at hP
    exact hP)
  refine ⟨Xv, Xu, h1, h2, ?_⟩
  funext s
  rw [← nbpMap_eq P Xv s false, ← nbpMap_eq P Xu s false, h3]

end NonOblivious

/-! ### Small instances of the definitions -/

section Sanity

/-- A one-gate circuit on two inputs, AND of wires 0 and 1: it is well formed and computes AND. -/
example : WellFormed (G := 1) (n := 2) (fun _ => (0, 0, 1)) ∧
    ∀ x : Fin 2 → Bool, evalTable (G := 1) (n := 2) (fun _ => (0, 0, 1)) x = (x 0 && x 1) := by
  refine ⟨?_, by decide⟩
  unfold WellFormed
  decide

/-- So AND of two variables has complexity at most 1. -/
example : complexity (fun x : Fin 2 → Bool => x 0 && x 1) ≤ 1 := by
  have hmem : 1 ∈ {G | ∃ code : Fin G → Fin 3 × Fin (G + 2) × Fin (G + 2),
      WellFormed code ∧ evalTable code = fun x : Fin 2 → Bool => x 0 && x 1} :=
    ⟨fun _ => (0, 0, 1), by unfold WellFormed; decide, by decide⟩
  exact Nat.sInf_le hmem

/-- A circuit without gates computes the last input, so that function has complexity 0. -/
example : complexity (fun x : Fin 2 → Bool => x 1) = 0 := by
  have hmem : 0 ∈ {G | ∃ code : Fin G → Fin 3 × Fin (G + 2) × Fin (G + 2),
      WellFormed code ∧ evalTable code = fun x : Fin 2 → Bool => x 1} :=
    ⟨fun k => k.elim0, fun k => k.elim0, by decide⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

/-- The negation of one variable is not computed without gates: its complexity is exactly 1. -/
example : complexity (fun x : Fin 1 → Bool => !x 0) = 1 := by
  apply le_antisymm
  · have hmem : 1 ∈ {G | ∃ code : Fin G → Fin 3 × Fin (G + 1) × Fin (G + 1),
        WellFormed code ∧ evalTable code = fun x : Fin 1 → Bool => !x 0} :=
      ⟨fun _ => (2, 0, 0), by unfold WellFormed; decide, by decide⟩
    exact Nat.sInf_le hmem
  · apply le_complexity (by norm_num)
    intro G hG code _ hev
    obtain rfl : G = 0 := by omega
    have := congrFun hev (fun _ => true)
    simp [evalTable, wires] at this

/-- The empty program has value 1. -/
example (X : Fin 3 → Bool) : progVal (S := ℕ) [] X = 1 := rfl

/-- A program of length 2 over the multiplicative monoid of `ℕ`. -/
example : progVal (S := ℕ)
    [((0 : Fin 2), fun b => if b then 2 else 3), (1, fun b => if b then 5 else 7)]
    (fun i => decide (i = 0)) = 14 := by
  decide

/-- Five points and two colours: some colour has a chain with two steps. -/
example (c : Fin 5 → Fin 5 → Bool) :
    ∃ (p : Bool) (a : Fin 3 → Fin 5), StrictMono a ∧
      ∀ e : Fin 2, c (a e.castSucc) (a e.succ) = p :=
  exists_chain_fun c 2 (by simp)

end Sanity

end SP395

#print axioms SP395.few_reads
#print axioms SP395.sweep_lemma
#print axioms SP395.exists_chain_same
#print axioms SP395.complexity_le_of_support
#print axioms SP395.lt_complexity_of_notMem
#print axioms SP395.core
#print axioms SP395.gapMCSP_program_same_value
#print axioms SP395.gapMCSP_program_lower_bound
#print axioms SP395.no_program_decides_gapMCSP
#print axioms SP395.gapMCSP_program_lower_bound_fin
#print axioms SP395.exists_hard_subset
#print axioms SP395.core_embed
#print axioms SP395.gapMCSP_program_general
#print axioms SP395.gapMCSP_program_lower_bound_of_one_lt
#print axioms SP395.no_program_decides_MCSP
#print axioms SP395.gapMCSP_branching_program_lower_bound
#print axioms SP395.no_branching_program_decides_gapMCSP
#print axioms SP395.gapMCSP_branching_program_lower_bound_gen
#print axioms SP395.gapMCSP_nonoblivious_bp_lower_bound

-- End of pathfinding/sp395/lean/GapMCSPFull.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_13ca31c7
