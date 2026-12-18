import Mathlib

/-
  pathfinding/sp362/lean/Lemma42.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_3d722297.
-/

/-!
# SP362: Xiao's Lemma 4.2 (arXiv 2612.22450 v1) on an arbitrary finite simple graph

Standalone file (Mathlib only). `Orient`, `ELab`, `esupp`, `cob`, `XEquiv`, `XGood` restate the
definitions of side-project361 `TheoremBCor.lean` with identical content.

Paper map (NOTES.md quotes the text):
* `nu`: a minimum-support representative of a potential, chosen once per class (Section 4.2).
* `Omega`: the quotient `(Z/q)^E / im B^T`; the space is `V = Omega → K` with basis `vb`.
* `Xop`: the shift (4.3); `Tsh`: the Fourier projections (4.6).
* `Psi`: transfer map from the group algebra `K[(Z/q)^E]` to `V` at a good labeling `c`; it
  carries out the bookkeeping behind (4.4) and the "usual cyclic character identities".
* `LocalEval`: Definition 3.1; `tseitin`: the CNF `F_{b,q}` of Section 2.1 on a general graph.
* Main theorem: `lemma42`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace SP362

/-! ## T1. The setting -/

/-- An orientation of the pairs of `ι` (as in 361): for distinct `i, j` exactly one of `r i j`,
`r j i` holds; the edge `{i, j}` runs from `i` (tail) to `j` (head) when `r i j`. -/
structure Orient (ι : Type) where
  r : ι → ι → Prop
  dec : DecidableRel r
  tourn : ∀ i j, i ≠ j → (r i j ↔ ¬ r j i)

attribute [instance] Orient.dec

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Setting

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : Orient ι)

/-- Edge labelings `(Z/q)^E`. -/
abbrev ELab := G.edgeSet → ZMod q

/-- The support of an edge labeling. -/
def esupp (a : ELab G q) : Finset G.edgeSet := univ.filter (fun e => a e ≠ 0)

/-- `g_tail - g_head` on an unordered pair, read along the orientation. -/
def cobVal (g : ι → ZMod q) : Sym2 ι → ZMod q :=
  Sym2.lift ⟨fun i j => if o.r i j then g i - g j else g j - g i, by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h : o.r i j
      · have h' : ¬ o.r j i := (o.tourn i j hij).1 h
        simp [h, h']
      · have h' : o.r j i := by
          by_contra h'; exact h ((o.tourn i j hij).2 h')
        simp [h, h']⟩

theorem cobVal_mk (g : ι → ZMod q) (i j : ι) :
    cobVal q o g s(i, j) = if o.r i j then g i - g j else g j - g i := rfl

/-- The coboundary `B^T g` (`g_tail - g_head` on each edge). -/
def cob (g : ι → ZMod q) : ELab G q := fun e => cobVal q o g e.1

/-- Xiao's (4.1): `s(x + B^T g) = s(x) + g` up to a constant. -/
def XEquiv (s : ELab G q → ι → ZMod q) : Prop :=
  ∀ (x : ELab G q) (g : ι → ZMod q), ∃ t : ZMod q, ∀ i, s (x + cob G q o g) i = s x i + g i + t

/-- Xiao's (4.2): for every `a` supported on at most `L` edges, `s(x + a) - s(x)` agrees with a
constant outside at most `n/20` vertices. -/
def XGood (L : ℕ) (s : ELab G q → ι → ZMod q) (x : ELab G q) : Prop :=
  ∀ a : ELab G q, (esupp G q a).card ≤ L → ∃ t : ZMod q,
    ((univ.filter (fun i => s (x + a) i - s x i ≠ t)).card : ℝ) ≤ (Fintype.card ι : ℝ) / 20

theorem cob_add (g g' : ι → ZMod q) : cob G q o (g + g') = cob G q o g + cob G q o g' := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    show cobVal q o (g + g') s(i, j) = cobVal q o g s(i, j) + cobVal q o g' s(i, j)
    simp only [cobVal_mk, Pi.add_apply]
    split_ifs <;> ring

theorem cob_zero : cob G q o 0 = 0 := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    show cobVal q o 0 s(i, j) = 0
    simp only [cobVal_mk, Pi.zero_apply]
    split_ifs <;> ring

/-- `B^T` as an additive map. -/
def cobHom : (ι → ZMod q) →+ ELab G q where
  toFun := cob G q o
  map_zero' := cob_zero G q o
  map_add' := cob_add G q o

/-- `im B^T`. -/
def cobRange : AddSubgroup (ELab G q) := (cobHom G q o).range

theorem cob_mem (g : ι → ZMod q) : cob G q o g ∈ cobRange G q o := ⟨g, rfl⟩

/-- The edges at a vertex. -/
def incE (v : ι) : Finset G.edgeSet := univ.filter (fun e => v ∈ (e : Sym2 ι))

/-- `B_{v,e}` for all `e`: the row `v` of the incidence matrix, `= (B^T 1_v)_e`. -/
def Bv (v : ι) : ELab G q := cob G q o (Pi.single v 1)

theorem Bv_off {v : ι} {e : G.edgeSet} (he : e ∉ incE G v) : Bv G q o v e = 0 := by
  obtain ⟨e, hE⟩ := e
  have hv : v ∉ e := by simpa [incE] using he
  clear he
  revert hE hv
  induction e using Sym2.ind with
  | _ i j =>
    intro hE hv
    have hi : i ≠ v := fun h => hv (h ▸ Sym2.mem_mk_left i j)
    have hj : j ≠ v := fun h => hv (h ▸ Sym2.mem_mk_right i j)
    show cobVal q o (Pi.single v 1) s(i, j) = 0
    simp [cobVal_mk, Pi.single_apply, hi, hj]

theorem esupp_Bv (v : ι) : esupp G q (Bv G q o v) ⊆ incE G v := by
  intro e he
  by_contra h
  exact (mem_filter.1 he).2 (Bv_off G q o h)

/-- The unit array at edge `e`. -/
def unitE (e : G.edgeSet) : ELab G q := Pi.single e 1

theorem esupp_add (a b : ELab G q) : esupp G q (a + b) ⊆ esupp G q a ∪ esupp G q b := by
  intro e he
  simp only [esupp, mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at he ⊢
  by_contra h
  push Not at h
  exact he (by rw [h.1, h.2, add_zero])

theorem esupp_nsmul_unitE (n : ℕ) (e : G.edgeSet) : esupp G q (n • unitE G q e) ⊆ {e} := by
  intro e' he'
  rw [esupp, mem_filter] at he'
  rw [mem_singleton]
  by_contra h
  exact he'.2 (by rw [Pi.smul_apply, unitE, Pi.single_eq_of_ne h, smul_zero])

theorem esupp_zero : esupp G q 0 = ∅ := by
  ext e; simp [esupp]

end Setting

/-! ## T2. Potentials and minimum-support representatives -/

section Potentials

variable (q : ℕ) [NeZero q]

/-- Support of a vertex function. -/
def vsupp (g : ι → ZMod q) : Finset ι := univ.filter (fun i => g i ≠ 0)

/-- The constant function. -/
def cst (k : ZMod q) : ι → ZMod q := fun _ => k

/-- All representatives of the potential `[g]`. -/
def cands (g : ι → ZMod q) : Finset (ι → ZMod q) := univ.image (fun k : ZMod q => g + cst q k)

/-- A minimum-support element of a finite set of functions; it depends only on the set. -/
def minRep (S : Finset (ι → ZMod q)) : ι → ZMod q :=
  if h : S.Nonempty then Classical.choose (S.exists_min_image (fun f => (vsupp q f).card) h)
  else 0

/-- Xiao's `ν`: a minimum-support representative of `[g]`, the same for the whole class. -/
def nu (g : ι → ZMod q) : ι → ZMod q := minRep q (cands q g)

theorem cands_nonempty (g : ι → ZMod q) : (cands q g).Nonempty :=
  ⟨g + cst q 0, mem_image_of_mem _ (mem_univ 0)⟩

theorem minRep_spec {S : Finset (ι → ZMod q)} (h : S.Nonempty) :
    minRep q S ∈ S ∧ ∀ f ∈ S, (vsupp q (minRep q S)).card ≤ (vsupp q f).card := by
  simp only [minRep, h, ↓reduceDIte]; exact Classical.choose_spec (S.exists_min_image _ h)

theorem nu_rep (g : ι → ZMod q) : ∃ k, nu q g = g + cst q k := by
  obtain ⟨hm, -⟩ := minRep_spec q (cands_nonempty q g)
  obtain ⟨k, -, hk⟩ := mem_image.1 hm
  exact ⟨k, hk.symm⟩

theorem nu_min (g : ι → ZMod q) (k : ZMod q) :
    (vsupp q (nu q g)).card ≤ (vsupp q (g + cst q k)).card :=
  (minRep_spec q (cands_nonempty q g)).2 _ (mem_image_of_mem _ (mem_univ k))

theorem cands_add_cst (g : ι → ZMod q) (k : ZMod q) : cands q (g + cst q k) = cands q g := by
  ext f
  simp only [cands, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨k + j, by funext i; simp [cst, add_assoc]⟩
  · rintro ⟨j, rfl⟩; exact ⟨j - k, by funext i; simp [cst]⟩

theorem nu_add_cst (g : ι → ZMod q) (k : ZMod q) : nu q (g + cst q k) = nu q g := by
  unfold nu; rw [cands_add_cst]

theorem cst_zero : cst (ι := ι) q 0 = 0 := rfl

theorem vsupp_add_cst_neg (g : ι → ZMod q) (t : ZMod q) :
    vsupp q (g + cst q (-t)) = univ.filter (fun i => g i ≠ t) := by
  ext i
  rw [vsupp, mem_filter, mem_filter]
  simp only [mem_univ, true_and, Pi.add_apply, cst]
  rw [← sub_eq_add_neg, sub_ne_zero]

theorem vsupp_eq_empty {g : ι → ZMod q} (h : vsupp q g = ∅) : g = 0 := by
  funext i
  by_contra hi
  have : i ∈ vsupp q g := by rw [vsupp, mem_filter]; exact ⟨mem_univ _, by simpa using hi⟩
  rw [h] at this; simp at this

theorem nu_zero : nu q (0 : ι → ZMod q) = 0 := by
  apply vsupp_eq_empty
  have h := nu_min q (0 : ι → ZMod q) 0
  rw [cst_zero, add_zero] at h
  have h0 : vsupp q (0 : ι → ZMod q) = ∅ := by ext i; simp [vsupp]
  rw [h0, card_empty, Nat.le_zero, card_eq_zero] at h
  exact h

theorem vsupp_sub (f g : ι → ZMod q) : vsupp q (f - g) ⊆ vsupp q f ∪ vsupp q g := by
  intro i hi
  simp only [vsupp, mem_filter, mem_univ, true_and, mem_union, Pi.sub_apply] at hi ⊢
  by_contra h; push Not at h
  exact hi (by rw [h.1, h.2, sub_zero])

theorem vsupp_add (f g : ι → ZMod q) : vsupp q (f + g) ⊆ vsupp q f ∪ vsupp q g := by
  intro i hi
  simp only [vsupp, mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
  by_contra h; push Not at h
  exact hi (by rw [h.1, h.2, add_zero])

theorem vsupp_single (v : ι) : vsupp q (Pi.single v (1 : ZMod q)) ⊆ {v} := by
  intro i hi
  simp only [vsupp, mem_filter, mem_univ, true_and] at hi
  rw [mem_singleton]
  by_contra h
  exact hi (Pi.single_eq_of_ne h _)

/-- "Two representatives of support less than n/2 agree at some vertex and differ by a constant,
so they coincide": in the form used, two representatives whose supports add up to less than `n`
coincide. -/
theorem eq_of_small {f g : ι → ZMod q} {k : ZMod q} (hfg : f = g + cst q k)
    (hs : (vsupp q f).card + (vsupp q g).card < Fintype.card ι) : f = g := by
  by_cases hk : k = 0
  · subst hk; rw [hfg, cst_zero, add_zero]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/Lemma42.lean · wm__gh_jkivilin_3d722297_1
  · exfalso
    have hcover : (univ : Finset ι) ⊆ vsupp q f ∪ vsupp q g := by
      intro i _
      by_contra hi
      simp only [vsupp, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hi
      apply hk
      have := congrFun hfg i
      simp only [Pi.add_apply, cst] at this
      rw [hi.1, hi.2, zero_add] at this
      exact this.symm
    have h1 := card_le_card hcover
    have h2 := card_union_le (vsupp q f) (vsupp q g)
    rw [card_univ] at h1
    omega

/-- The pairing `β · g`. -/
def dot (β g : ι → ZMod q) : ZMod q := ∑ i, β i * g i

private theorem wm__gh_jkivilin_3d722297_1 : True := trivial

theorem dot_add (β f g : ι → ZMod q) : dot q β (f + g) = dot q β f + dot q β g := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_sub (β f g : ι → ZMod q) : dot q β (f - g) = dot q β f - dot q β g := by
  simp [dot, mul_sub, sum_sub_distrib]

theorem dot_single (β : ι → ZMod q) (v : ι) : dot q β (Pi.single v 1) = β v := by
  simp [dot, Pi.single_apply]

theorem dot_zero (β : ι → ZMod q) : dot q β 0 = 0 := by simp [dot]

end Potentials

/-! ## The key lemmas at a good labeling (the support counts behind (4.4) and (4.5)) -/

section Key

variable {G : SimpleGraph ι} [DecidableRel G.Adj] {q : ℕ} [NeZero q] {o : Orient ι}
variable {s : ELab G q → ι → ZMod q} {L : ℕ}

/-- `d_c(a) = ν(s(c + a) - s(c))`. -/
def dd (s : ELab G q → ι → ZMod q) (c a : ELab G q) : ι → ZMod q := nu q (s (c + a) - s c)

theorem dd_zero (c : ELab G q) : dd s c 0 = 0 := by
  unfold dd; rw [add_zero, sub_self, nu_zero]

/-- At a good `c`, `‖d_c(a)‖₀ ≤ n/20` for `|supp a| ≤ L`. -/
theorem dd_small {c a : ELab G q} (hc : XGood G q L s c) (ha : (esupp G q a).card ≤ L) :
    ((vsupp q (dd s c a)).card : ℝ) ≤ (Fintype.card ι : ℝ) / 20 := by
  obtain ⟨t, ht⟩ := hc a ha
  have h1 := nu_min q (s (c + a) - s c) (-t)
  rw [vsupp_add_cst_neg] at h1
  have h2 : ((vsupp q (dd s c a)).card : ℝ)
      ≤ ((univ.filter (fun i => (s (c + a) - s c) i ≠ t)).card : ℝ) := by exact_mod_cast h1
  simpa only [Pi.sub_apply] using h2.trans ht

/-- The telescoping identity behind (4.4): at a good `c`, for `a, a'` supported on at most `L`
edges, `ν(s(c + a') - s(c + a)) = d_c(a') - d_c(a)`. Only `n > 0` is used. -/
theorem nu_diff (hn : 0 < Fintype.card ι) {c a a' : ELab G q} (hc : XGood G q L s c)
    (ha : (esupp G q a).card ≤ L) (ha' : (esupp G q a').card ≤ L) :
    nu q (s (c + a') - s (c + a)) = dd s c a' - dd s c a := by
  set h := dd s c a' - dd s c a with hh
  obtain ⟨k1, hk1⟩ := nu_rep q (s (c + a') - s c)
  obtain ⟨k2, hk2⟩ := nu_rep q (s (c + a) - s c)
  have hX : s (c + a') - s (c + a) = h + cst q (k2 - k1) := by
    rw [hh]; unfold dd; rw [hk1, hk2]; funext i; simp [cst]; ring
  rw [hX, nu_add_cst]
  obtain ⟨k3, hk3⟩ := nu_rep q h
  apply eq_of_small q hk3
  have hmin := nu_min q h 0
  rw [cst_zero, add_zero] at hmin
  have hsub : ((vsupp q h).card : ℝ) ≤ (vsupp q (dd s c a')).card + (vsupp q (dd s c a)).card := by
    have := (card_le_card (vsupp_sub q (dd s c a') (dd s c a))).trans
      (card_union_le _ _)
    exact_mod_cast this
  have h1 := dd_small hc ha
  have h2 := dd_small hc ha'
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have : ((vsupp q (nu q h)).card : ℝ) + (vsupp q h).card < Fintype.card ι := by
    have : ((vsupp q (nu q h)).card : ℝ) ≤ (vsupp q h).card := by exact_mod_cast hmin
    linarith
  exact_mod_cast this

/-- The vertex identity behind (4.5): at a good `c`, if `a` and `a + B^T 1_v` are supported on at
most `L` edges, `d_c(a + B^T 1_v) = d_c(a) + 1_v`. Uses `n ≥ 2`. -/
theorem dd_vertex (hn : 2 ≤ Fintype.card ι) (hs : XEquiv G q o s) {c a : ELab G q}
    (hc : XGood G q L s c) (v : ι) (ha : (esupp G q a).card ≤ L)
    (hab : (esupp G q (a + Bv G q o v)).card ≤ L) :
    dd s c (a + Bv G q o v) = dd s c a + Pi.single v 1 := by
  obtain ⟨t, ht⟩ := hs (c + a) (Pi.single v 1)
  obtain ⟨k, hk⟩ := nu_rep q (s (c + a) - s c)
  set Y := s (c + a) - s c + Pi.single v 1 with hY
  have h1 : dd s c (a + Bv G q o v) = nu q Y := by
    unfold dd
    have : s (c + (a + Bv G q o v)) - s c = Y + cst q t := by
      rw [← add_assoc]; unfold Bv
      funext i; rw [Pi.sub_apply, ht i]; simp [hY, cst]; ring
    rw [this, nu_add_cst]
  obtain ⟨k', hk'⟩ := nu_rep q Y
  rw [h1]
  have h2 : dd s c a + Pi.single v 1 = Y + cst q k := by
    unfold dd; rw [hk, hY]; funext i; simp [cst]; ring
  apply eq_of_small q (k := k' - k)
  · rw [hk', h2]; funext i; simp [cst]
  · have hA := dd_small hc hab
    rw [h1] at hA
    have hB := dd_small hc ha
    have hC : ((vsupp q (dd s c a + Pi.single v 1)).card : ℝ) ≤ (vsupp q (dd s c a)).card + 1 := by
      have := (card_le_card (vsupp_add q (dd s c a) (Pi.single v 1))).trans
        (card_union_le _ _)
      have h1' := card_le_card (vsupp_single q v)
      rw [card_singleton] at h1'
      have : (vsupp q (dd s c a + Pi.single v 1)).card ≤ (vsupp q (dd s c a)).card + 1 := by
        omega
      exact_mod_cast this
    have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have : ((vsupp q (nu q Y)).card : ℝ) + (vsupp q (dd s c a + Pi.single v 1)).card
        < Fintype.card ι := by linarith
    exact_mod_cast this

/-- Goodness is invariant under `c ↦ c + B^T g` (by (4.1)). -/
theorem good_shift (hs : XEquiv G q o s) {c : ELab G q} (hc : XGood G q L s c)
    (g : ι → ZMod q) : XGood G q L s (c + cob G q o g) := by
  intro a ha
  obtain ⟨t, ht⟩ := hc a ha
  obtain ⟨t1, ht1⟩ := hs (c + a) g
  obtain ⟨t2, ht2⟩ := hs c g
  refine ⟨t + (t1 - t2), ?_⟩
  have : univ.filter (fun i => s (c + cob G q o g + a) i - s (c + cob G q o g) i ≠ t + (t1 - t2))
      = univ.filter (fun i => s (c + a) i - s c i ≠ t) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [show c + cob G q o g + a = c + a + cob G q o g by abel, ht1 i, ht2 i]
    constructor
    · intro h h'; apply h; rw [← h']; ring
    · intro h h'; apply h; linear_combination h'
  rw [this]; exact ht

theorem good_shift_iff (hs : XEquiv G q o s) (c : ELab G q) (g : ι → ZMod q) :
    XGood G q L s (c + cob G q o g) ↔ XGood G q L s c := by
  constructor
  · intro h
    have := good_shift hs h (-g)
    rwa [add_assoc, ← cob_add, add_neg_cancel, cob_zero, add_zero] at this
  · intro h; exact good_shift hs h g

end Key

/-! ## Roots of unity; the Fourier projections in any `K`-algebra -/

section Roots

variable (q : ℕ) [NeZero q]

theorem pow_mod_q {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (n : ℕ) :
    x ^ n = x ^ (n % q) := by
  conv_lhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hx, one_pow, one_mul]

theorem pow_val_natCast {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (n : ℕ) :
    x ^ ((n : ZMod q).val) = x ^ n := by
  rw [ZMod.val_natCast, ← pow_mod_q q hx]

theorem pow_val_add {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (a b : ZMod q) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [← pow_add, ← pow_val_natCast q hx (a.val + b.val)]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem pow_val_mul {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (a b : ZMod q) :
    x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [← pow_mul, ← pow_val_natCast q hx (a.val * b.val)]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

variable {K : Type} [Field K]

/-- `ω^k` for `k ∈ Z/q`, with `k` represented in `{0, …, q-1}`. -/
def ep (ω : K) (k : ZMod q) : K := ω ^ k.val

variable {q} {ω : K}

theorem ep_zero : ep q ω 0 = 1 := by simp [ep]

theorem ep_add (hω : IsPrimitiveRoot ω q) (a b : ZMod q) :
    ep q ω (a + b) = ep q ω a * ep q ω b := pow_val_add q hω.pow_eq_one a b

theorem ep_mul (hω : IsPrimitiveRoot ω q) (a b : ZMod q) :
    ep q ω (a * b) = ep q ω a ^ b.val := pow_val_mul q hω.pow_eq_one a b

theorem ep_ne_zero (hω : IsPrimitiveRoot ω q) (a : ZMod q) : ep q ω a ≠ 0 :=
  pow_ne_zero _ (hω.ne_zero (NeZero.ne q))

theorem ep_ne_one (hω : IsPrimitiveRoot ω q) {k : ZMod q} (hk : k ≠ 0) : ep q ω k ≠ 1 := by
  intro h
  rw [ep, hω.pow_eq_one_iff_dvd] at h
  exact hk ((ZMod.val_eq_zero k).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt k)))

theorem ep_inj (hω : IsPrimitiveRoot ω q) {a b : ZMod q} (h : ep q ω a = ep q ω b) : a = b := by
  by_contra hab
  apply ep_ne_one hω (sub_ne_zero.2 hab)
  have h2 := ep_add hω (a - b) b
  rw [sub_add_cancel, h] at h2
  exact mul_right_cancel₀ (ep_ne_zero hω b) (h2.symm.trans (one_mul _).symm)

theorem ep_sum (hω : IsPrimitiveRoot ω q) {α : Type} (S : Finset α) (f : α → ZMod q) :
    ∏ x ∈ S, ep q ω (f x) = ep q ω (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, ih, ep_add hω]

/-- The character sum: `∑_j ω^(k j) = q [k = 0]`. -/
theorem char_sum (hω : IsPrimitiveRoot ω q) (k : ZMod q) :
    ∑ j : ZMod q, ep q ω (k * j) = if k = 0 then (q : K) else 0 := by
  split_ifs with hk
  · subst hk; simp [ep_zero, ZMod.card]
  · set S := ∑ j : ZMod q, ep q ω (k * j) with hS
    have h1 : S = S * ep q ω k := by
      conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))]
      rw [hS, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [Equiv.coe_addRight, mul_add, mul_one, ep_add hω]
    have h2 : S * (ep q ω k - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) (ep_ne_one hω hk)

variable {R : Type} [Ring R] [Algebra K R]

variable (q ω) in
/-- The Fourier projection (4.6), `q⁻¹ ∑_j ω^(-a j) x^j`, in any `K`-algebra. -/
def tt (x : R) (a : ZMod q) : R := (q : K)⁻¹ • ∑ j : ZMod q, ep q ω (-(a * j)) • x ^ j.val

theorem x_mul_tt (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a : ZMod q) :
    x * tt q ω x a = ep q ω a • tt q ω x a := by
  unfold tt
  rw [mul_smul_comm, smul_comm (ep q ω a) ((q : K)⁻¹)]
  congr 1
  rw [mul_sum, smul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
    (fun j => ep q ω a • ep q ω (-(a * j)) • x ^ j.val)]
  apply sum_congr rfl
  intro j _
  simp only [Equiv.coe_addRight]
  rw [mul_smul_comm, ← pow_succ', smul_smul, ← ep_add hω]
  have h1 : x ^ (j + 1).val = x ^ (j.val + 1) := by
    rw [← pow_val_natCast q hx (j.val + 1)]
    congr 2; push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, show a + -(a * (j + 1)) = -(a * j) by ring]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/Lemma42.lean · wm__gh_jkivilin_3d722297_2

private theorem wm__gh_jkivilin_3d722297_2 : True := trivial

theorem xpow_mul_tt (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a : ZMod q) (n : ℕ) :
    x ^ n * tt q ω x a = ep q ω a ^ n • tt q ω x a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, x_mul_tt hω hx, smul_smul, pow_succ, mul_comm]

/-- Orthogonality of the projections for one edge. -/
theorem tt_mul_tt (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a b : ZMod q) :
    tt q ω x b * tt q ω x a = if a = b then tt q ω x a else 0 := by
  have hq : (q : K) ≠ 0 := (hω.neZero').out
  have h1 : tt q ω x b * tt q ω x a
      = ((q : K)⁻¹ * ∑ j : ZMod q, ep q ω ((a - b) * j)) • tt q ω x a := by
    conv_lhs => rw [tt]
    rw [smul_mul_assoc, sum_mul]
    simp_rw [smul_mul_assoc, xpow_mul_tt hω hx, smul_smul]
    rw [← sum_smul, smul_smul]
    congr 2
    apply sum_congr rfl
    intro j _
    rw [← ep_mul hω, ← ep_add hω]
    congr 1; ring
  rw [h1, char_sum hω]
  split_ifs with h1' h2' h3'
  · rw [inv_mul_cancel₀ hq, one_smul]
  · exact absurd (sub_eq_zero.1 h1') h2'
  · exact absurd (sub_eq_zero.2 h3') h1'
  · rw [mul_zero, zero_smul]

theorem tt_idem (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a : ZMod q) :
    tt q ω x a * tt q ω x a = tt q ω x a := by
  rw [tt_mul_tt hω hx]; simp

/-- The projections for one edge sum to the identity. -/
theorem sum_tt (hω : IsPrimitiveRoot ω q) (x : R) : ∑ a : ZMod q, tt q ω x a = 1 := by
  have hq : (q : K) ≠ 0 := (hω.neZero').out
  unfold tt
  rw [← smul_sum, sum_comm]
  simp_rw [← sum_smul]
  have h : ∀ j : ZMod q, ∑ a : ZMod q, ep q ω (-(a * j)) = if j = 0 then (q : K) else 0 := by
    intro j
    have := char_sum hω (-j)
    simp only [neg_eq_zero] at this
    rw [← this]
    apply sum_congr rfl; intro a _; congr 1; ring
  simp_rw [h]
  simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, ZMod.val_zero, pow_zero]
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- For pairwise orthogonal elements, `∏ (1 - p a) = 1 - ∑ p a`. -/
theorem prod_one_sub {R : Type} [CommRing R] {α : Type} [DecidableEq α] (p : α → R)
    (hp : ∀ a b, a ≠ b → p a * p b = 0) (S : Finset α) :
    ∏ a ∈ S, (1 - p a) = 1 - ∑ a ∈ S, p a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [prod_insert hb, sum_insert hb, ih]
    have : p b * ∑ a ∈ S, p a = 0 := by
      rw [mul_sum]
      exact sum_eq_zero (fun a ha => hp b a (fun h => hb (h ▸ ha)))
    linear_combination this

/-- For commuting idempotents the product along a word is the product over its set of letters. -/
theorem list_prod_idem {R : Type} [CommMonoid R] {α : Type} [DecidableEq α] (f : α → R)
    (hf : ∀ i, f i * f i = f i) (w : List α) : (w.map f).prod = ∏ i ∈ w.toFinset, f i := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.toFinset_cons]
    by_cases h : i ∈ w.toFinset
    · rw [insert_eq_of_mem h, ← mul_prod_erase _ _ h, ← mul_assoc, hf]
    · rw [prod_insert h]

end Roots

/-! ## Definition 3.1: local evaluations of a CNF -/

section Def31

/-- A clause: a finite set of literals `(x, true) = x`, `(x, false) = ¬x`. -/
abbrev Clause (Var : Type) := Finset (Var × Bool)

variable (K : Type) [Field K] {Var : Type}

/-- The violation polynomial: `∏ (1 - x)` over positive literals times `∏ x` over negative ones. -/
def fC (C : Clause Var) : MvPolynomial Var K :=
  ∏ l ∈ C, (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1)

variable {K} {V : Type} [AddCommGroup V] [Module K V]

/-- `T_{i_1} ⋯ T_{i_s}` for the word `[i_1, …, i_s]` (the last letter acts first). -/
def wordOp (T : Var → Module.End K V) (w : List Var) : Module.End K V := (w.map T).prod

/-- A polynomial evaluated at `T`, with the factors of each monomial in the order `ord`. -/
def polyOp (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) (f : MvPolynomial Var K) :
    Module.End K V :=
  ∑ m ∈ f.support, f.coeff m • wordOp T (ord m)

/-- One fixed order for the factors of each monomial. -/
def canonOrd (m : Var →₀ ℕ) : List Var := m.toMultiset.toList

/-- **Definition 3.1.** A local evaluation through degree `D` of the CNF `F` on `V`: maps `T i`,
a subspace `U`; (1) for `u ∈ U`, `T_{i_s} ⋯ T_{i_1} u` with `s ≤ D` depends only on the set
`{i_1, …, i_s}`; (2) every clause has `deg f_C ≤ D` and `f_C(T) u = 0` on `U`. -/
structure LocalEval (K V : Type) [Field K] [AddCommGroup V] [Module K V] {Var : Type}
    [DecidableEq Var] (F : Set (Clause Var)) (D : ℕ) where
  T : Var → Module.End K V
  U : Submodule K V
  setDep : ∀ u ∈ U, ∀ w w' : List Var, w.length ≤ D → w'.length ≤ D →
    w.toFinset = w'.toFinset → wordOp T w u = wordOp T w' u
  deg : ∀ C ∈ F, (fC K C).totalDegree ≤ D
  kill : ∀ C ∈ F, ∀ u ∈ U, polyOp canonOrd T (fC K C) u = 0

theorem length_canonOrd (m : Var →₀ ℕ) : (canonOrd m).length = m.sum (fun _ e => e) := by
  unfold canonOrd
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

/-- The remark after Definition 3.1: on `U`, every order of the factors gives the same value
through degree `D`. -/
theorem polyOp_order_indep [DecidableEq Var] {F : Set (Clause Var)} {D : ℕ}
    (E : LocalEval K V F D) (ord : (Var →₀ ℕ) → List Var)
    (hord : ∀ m, ((ord m : List Var) : Multiset Var) = m.toMultiset)
    {f : MvPolynomial Var K} (hf : f.totalDegree ≤ D) {u : V} (hu : u ∈ E.U) :
    polyOp ord E.T f u = polyOp canonOrd E.T f u := by
  unfold polyOp
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  apply sum_congr rfl
  intro m hm
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  have hdeg := MvPolynomial.le_totalDegree hm
  apply E.setDep u hu
  · rw [← Multiset.coe_card, hord, Finsupp.card_toMultiset]; exact hdeg.trans hf
  · rw [length_canonOrd]; exact hdeg.trans hf
  · unfold canonOrd
    rw [List.toFinset, List.toFinset, hord, Multiset.coe_toList]

end Def31

/-! ## The Tseitin formula `F_{b,q}` of Section 2.1, on a general graph -/

section Tseitin

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : Orient ι)

/-- The variables `x_{e,a}`. -/
abbrev TVar := G.edgeSet × ZMod q

/-- Edge clause `⋁_a x_{e,a}`. -/
def edgePos (e : G.edgeSet) : Clause (TVar G q) := univ.image (fun a : ZMod q => ((e, a), true))

/-- Edge clause `¬x_{e,a} ∨ ¬x_{e,a'}`. -/
def edgePair (e : G.edgeSet) (a a' : ZMod q) : Clause (TVar G q) :=
  {((e, a), false), ((e, a'), false)}

/-- Vertex clause `⋁_{e ∋ v} ¬x_{e,y_e}` for the tuple `(y_e)_{e ∋ v}`. -/
def vertexCl (v : ι) (y : ELab G q) : Clause (TVar G q) :=
  (incE G v).image (fun e => ((e, y e), false))

/-- The Tseitin CNF with charge `β`: for each edge `e`, `⋁_a x_{e,a}` and all `¬x_{e,a} ∨ ¬x_{e,a'}`
with `a ≠ a'`; for each vertex `v` and each tuple `(y_e)_{e ∋ v}` with
`∑_{e ∋ v} B_{v,e} y_e ≠ β_v`, the clause `⋁_{e ∋ v} ¬x_{e,y_e}`. -/
def tseitin (β : ι → ZMod q) : Set (Clause (TVar G q)) :=
  {C | (∃ e, C = edgePos G q e) ∨ (∃ e a a', a ≠ a' ∧ C = edgePair G q e a a') ∨
    (∃ v, ∃ y : ELab G q, ∑ e ∈ incE G v, Bv G q o v e * y e ≠ β v ∧ C = vertexCl G q v y)}

end Tseitin

/-! ## Small algebra facts -/

section Misc

theorem multiset_map_prod {α R : Type} [CommMonoid R] (m : α →₀ ℕ) (f : α → R) :
    (m.toMultiset.map f).prod = ∏ i ∈ m.support, f i ^ m i := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem prod_smul_eq {K A α : Type} [Field K] [CommRing A] [Algebra K A] (S : Finset α)
    (c : α → K) (P : α → A) : ∏ x ∈ S, c x • P x = (∏ x ∈ S, c x) • ∏ x ∈ S, P x := by
  simp_rw [Algebra.smul_def]
  rw [prod_mul_distrib, map_prod]

theorem aeval_fC {K Var A : Type} [Field K] [CommRing A] [Algebra K A] (C : Clause Var)
    (F : Var → A) :
    MvPolynomial.aeval F (fC K C) = ∏ l ∈ C, (if l.2 then 1 - F l.1 else F l.1) := by
  unfold fC
  rw [map_prod]
  apply prod_congr rfl
  intro l _
  split_ifs <;> simp

theorem totalDegree_fC {K Var : Type} [Field K] (C : Clause Var) :
    (fC K C).totalDegree ≤ C.card := by
  unfold fC
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [card_eq_sum_ones]
  apply sum_le_sum
  intro l _
  split_ifs
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X]
    simp
  · rw [MvPolynomial.totalDegree_X]

end Misc

/-! ## T3–T6. The construction of Section 4.2 -/

section Construction

open Classical

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : Orient ι)

/-- The index set `Ω = (Z/q)^E / im B^T` of the basis of `V`. -/
abbrev Omega := ELab G q ⧸ cobRange G q o

/-- The class `[c] ∈ Ω`. -/
abbrev cls (c : ELab G q) : Omega G q o := QuotientAddGroup.mk c

/-- The basis vector `v[w]` of `V = Ω → K`. -/
def vb (K : Type) [Field K] (w : Omega G q o) : Omega G q o → K := Pi.single w 1

/-- The group algebra `K[(Z/q)^E]`, used to track products of shifts at a good labeling. -/
abbrev GA (K : Type) [Field K] := AddMonoidAlgebra K (ELab G q)

/-- The generator `[unit e]` of the group algebra. -/
def xg (K : Type) [Field K] (e : G.edgeSet) : GA G q K := AddMonoidAlgebra.single (unitE G q e) 1

/-- Elements of the group algebra supported on labelings supported in `S`. -/
def MS (K : Type) [Field K] (S : Finset G.edgeSet) : Submodule K (GA G q K) :=
  Submodule.span K {P | ∃ a : ELab G q, esupp G q a ⊆ S ∧ P = AddMonoidAlgebra.single a 1}

variable {K : Type} [Field K] (β : ι → ZMod q) (s : ELab G q → ι → ZMod q) (ω : K)

/-- The scalar of (4.3) at a class, computed at its chosen representative. -/
def phi (e : G.edgeSet) (w : Omega G q o) : K :=
  ep q ω (dot q β (nu q (s (Quotient.out w + unitE G q e) - s (Quotient.out w))))

/-- The shift (4.3): `X_e v[c] = ω^(β·ν(s(c+e) - s(c))) v[c+e]`. -/
def Xop (e : G.edgeSet) : Module.End K (Omega G q o → K) where
  toFun f w := phi G q o β s ω e (w - cls G q o (unitE G q e)) * f (w - cls G q o (unitE G q e))
  map_add' f g := by funext w; simp only [Pi.add_apply]; ring
  map_smul' r f := by funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The Fourier projections (4.6), `T_{e,a} = q⁻¹ ∑_j ω^(-a j) X_e^j`, for the variable
`x_{e,a}`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/Lemma42.lean · wm__gh_jkivilin_3d722297_3
def Tsh (i : TVar G q) : Module.End K (Omega G q o → K) := tt q ω (Xop G q o β s ω i.1) i.2

/-- Their counterparts in the group algebra. -/
def tA (i : TVar G q) : GA G q K := tt q ω (xg G q K i.1) i.2

/-- The transfer map at `c`: `[a] ↦ ω^(β·d_c(a)) v[c + a]`. -/
def Psi (c : ELab G q) : GA G q K →ₗ[K] (Omega G q o → K) :=
  (Finsupp.linearCombination K (fun a : ELab G q =>
      ep q ω (dot q β (dd s c a)) • vb G q o K (cls G q o (c + a)))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- `U`: the span of the good classes. -/
def Usp (K : Type) [Field K] (L : ℕ) : Submodule K (Omega G q o → K) :=
  Submodule.span K (Set.range (fun w : {w : Omega G q o // XGood G q L s (Quotient.out w)} =>
    vb G q o K w.1))

variable {G q o β s ω}

private theorem wm__gh_jkivilin_3d722297_3 : True := trivial

theorem cls_add (a b : ELab G q) : cls G q o (a + b) = cls G q o a + cls G q o b :=
  QuotientAddGroup.mk_add _ a b

theorem cls_add_cob (c : ELab G q) (g : ι → ZMod q) :
    cls G q o (c + cob G q o g) = cls G q o c :=
  QuotientAddGroup.mk_add_of_mem c (cob_mem G q o g)

theorem out_cls (c : ELab G q) : ∃ g, Quotient.out (cls G q o c) = c + cob G q o g := by
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_add (cobRange G q o) c
  obtain ⟨g, hg⟩ := AddMonoidHom.mem_range.1 h.2
  exact ⟨g, by rw [hh, ← hg]; rfl⟩

theorem good_out_iff (hs : XEquiv G q o s) (L : ℕ) (c : ELab G q) :
    XGood G q L s (Quotient.out (cls G q o c)) ↔ XGood G q L s c := by
  obtain ⟨g, hg⟩ := out_cls (o := o) c
  rw [hg]; exact good_shift_iff hs c g

theorem phi_cls (hs : XEquiv G q o s) (c : ELab G q) (e : G.edgeSet) :
    phi G q o β s ω e (cls G q o c) = ep q ω (dot q β (nu q (s (c + unitE G q e) - s c))) := by
  obtain ⟨g, hg⟩ := out_cls (o := o) c
  unfold phi
  rw [hg]
  obtain ⟨t1, ht1⟩ := hs (c + unitE G q e) g
  obtain ⟨t2, ht2⟩ := hs c g
  have : s (c + cob G q o g + unitE G q e) - s (c + cob G q o g)
      = (s (c + unitE G q e) - s c) + cst q (t1 - t2) := by
    funext i
    rw [show c + cob G q o g + unitE G q e = c + unitE G q e + cob G q o g by abel]
    simp only [Pi.sub_apply, Pi.add_apply, ht1 i, ht2 i, cst]
    ring
  rw [this, nu_add_cst]

theorem Xop_vb (hs : XEquiv G q o s) (c : ELab G q) (e : G.edgeSet) :
    Xop G q o β s ω e (vb G q o K (cls G q o c))
      = ep q ω (dot q β (nu q (s (c + unitE G q e) - s c))) • vb G q o K (cls G q o (c + unitE G q e)) := by
  rw [← phi_cls hs c e]
  funext w
  simp only [Xop, LinearMap.coe_mk, AddHom.coe_mk, vb, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases h : w = cls G q o (c + unitE G q e)
  · have h' : w - cls G q o (unitE G q e) = cls G q o c := by
      rw [h, cls_add, add_sub_cancel_right]
    rw [if_pos h', if_pos h, h']
  · have h' : w - cls G q o (unitE G q e) ≠ cls G q o c := by
      intro h'; apply h; rw [← sub_add_cancel w (cls G q o (unitE G q e)), h', cls_add]
    rw [if_neg h', if_neg h, mul_zero, mul_zero]

theorem Psi_single (c a : ELab G q) (r : K) :
    Psi G q o β s ω c (AddMonoidAlgebra.single a r)
      = r • (ep q ω (dot q β (dd s c a)) • vb G q o K (cls G q o (c + a))) := by
  simp [Psi, Finsupp.linearCombination_single]

theorem Psi_one (c : ELab G q) : Psi G q o β s ω c 1 = vb G q o K (cls G q o c) := by
  rw [AddMonoidAlgebra.one_def, Psi_single, dd_zero, dot_zero, ep_zero, one_smul, one_smul,
    add_zero]

theorem single_mem_MS {S : Finset G.edgeSet} {a : ELab G q} (ha : esupp G q a ⊆ S) (r : K) :
    AddMonoidAlgebra.single a r ∈ MS G q K S := by
  have : AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : K) := by
    rw [AddMonoidAlgebra.smul_single', mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem mul_mem_MS {S : Finset G.edgeSet} {P Q : GA G q K} (hP : P ∈ MS G q K S)
    (hQ : Q ∈ MS G q K S) : P * Q ∈ MS G q K S := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hQ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      exact single_mem_MS ((esupp_add G q a b).trans (union_subset ha hb)) 1
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

theorem one_mem_MS (S : Finset G.edgeSet) : (1 : GA G q K) ∈ MS G q K S := by
  rw [AddMonoidAlgebra.one_def]
  exact single_mem_MS (by rw [esupp_zero]; exact empty_subset _) 1

theorem xg_pow_mem_MS {S : Finset G.edgeSet} {e : G.edgeSet} (he : e ∈ S) (n : ℕ) :
    xg G q K e ^ n ∈ MS G q K S := by
  rw [xg, AddMonoidAlgebra.single_pow, one_pow]
  exact single_mem_MS ((esupp_nsmul_unitE G q n e).trans (singleton_subset_iff.2 he)) 1

theorem xg_pow_q (e : G.edgeSet) : xg G q K e ^ q = 1 := by
  rw [xg, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def]
  congr 1
  funext e'
  simp [unitE, Pi.single_apply]

theorem tA_mem_MS {S : Finset G.edgeSet} {i : TVar G q} (hi : i.1 ∈ S) :
    tA G q ω i ∈ MS G q K S := by
  unfold tA tt
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (xg_pow_mem_MS hi _)))

theorem esupp_unitE (e : G.edgeSet) : esupp G q (unitE G q e) ⊆ {e} := by
  simpa using esupp_nsmul_unitE G q 1 e

theorem tA_idem (hω : IsPrimitiveRoot ω q) (i : TVar G q) :
    tA G q ω i * tA G q ω i = tA G q ω i :=
  tt_idem hω (xg_pow_q i.1) i.2

theorem tA_orth (hω : IsPrimitiveRoot ω q) (e : G.edgeSet) {a b : ZMod q} (hab : a ≠ b) :
    tA G q ω (e, a) * tA G q ω (e, b) = 0 := by
  have h := tt_mul_tt hω (xg_pow_q (K := K) e) b a
  rw [if_neg (Ne.symm hab)] at h
  exact h

theorem sum_tA (hω : IsPrimitiveRoot ω q) (e : G.edgeSet) :
    ∑ a : ZMod q, tA G q ω (e, a) = 1 :=
  sum_tt hω (xg G q K e)

/-- **(4.4), one step.** At a good `c`, on elements supported in a set `S` of at most `L` edges
containing `e`, the shift `X_e` acts through multiplication by `[e]`. -/
theorem Xop_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    {e : G.edgeSet} (he : e ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
    Xop G q o β s ω e (Psi G q o β s ω c P) = Psi G q o β s ω c (xg G q K e * P) := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have hau : esupp G q (a + unitE G q e) ⊆ S :=
      (esupp_add G q _ _).trans (union_subset ha ((esupp_unitE e).trans
        (singleton_subset_iff.2 he)))
    have key := nu_diff hn hc ((card_le_card ha).trans hS) ((card_le_card hau).trans hS)
    rw [xg, AddMonoidAlgebra.single_mul_single, one_mul, Psi_single, Psi_single, one_smul,
      one_smul, map_smul, Xop_vb hs, smul_smul,
      show c + a + unitE G q e = c + (a + unitE G q e) by abel, key, dot_sub, ← ep_add hω,
      add_sub_cancel, add_comm (unitE G q e) a]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add, map_add]
  | smul r x _ hx => rw [map_smul, map_smul, hx, mul_smul_comm, map_smul]

theorem Xpow_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    {e : G.edgeSet} (he : e ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) (n : ℕ) :
    (Xop G q o β s ω e ^ n) (Psi G q o β s ω c P) = Psi G q o β s ω c (xg G q K e ^ n * P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih,
      Xop_Psi hn hω hs hc hS he (mul_mem_MS (xg_pow_mem_MS he n) hP), ← mul_assoc, ← pow_succ']

/-- **(4.6) transferred.** `T_{e,a}` acts through multiplication by its counterpart. -/
theorem Tsh_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    {i : TVar G q} (hi : i.1 ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
    Tsh G q o β s ω i (Psi G q o β s ω c P) = Psi G q o β s ω c (tA G q ω i * P) := by
  unfold Tsh tA tt
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_mul_assoc, sum_mul, map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply, Xpow_Psi hn hω hs hc hS hi hP, smul_mul_assoc, map_smul]

/-- **(4.4) for words.** A word of projections on letters with edges in `S` acts on `Ψ_c P`
through the product of the counterparts. -/
theorem word_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    (w : List (TVar G q)) (hw : ∀ i ∈ w, i.1 ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
    wordOp (Tsh G q o β s ω) w (Psi G q o β s ω c P)
        = Psi G q o β s ω c ((w.map (tA G q ω)).prod * P) ∧
      (w.map (tA G q ω)).prod * P ∈ MS G q K S := by
  induction w with
  | nil => simp only [wordOp, List.map_nil, List.prod_nil, one_mul]; exact ⟨rfl, hP⟩
  | cons i w ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    have hi := hw i List.mem_cons_self
    refine ⟨?_, ?_⟩
    · show ((Tsh G q o β s ω i) * wordOp (Tsh G q o β s ω) w) (Psi G q o β s ω c P) = _
      rw [Module.End.mul_apply, h1, Tsh_Psi hn hω hs hc hS hi h2, List.map_cons, List.prod_cons,
        mul_assoc]
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      exact mul_mem_MS (tA_mem_MS hi) h2

/-- On a good basis vector, a word of length at most `L` gives `Ψ_c` of the product of the
counterparts over the SET of its letters. -/
theorem word_vb (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (w : List (TVar G q)) (hw : w.length ≤ L) :
    wordOp (Tsh G q o β s ω) w (vb G q o K (cls G q o c))
      = Psi G q o β s ω c (∏ i ∈ w.toFinset, tA G q ω i) := by
  have hS : (w.toFinset.image Prod.fst).card ≤ L :=
    (card_image_le.trans (List.toFinset_card_le w)).trans hw
  have hw' : ∀ i ∈ w, i.1 ∈ w.toFinset.image Prod.fst :=
    fun i hi => mem_image_of_mem _ (List.mem_toFinset.2 hi)
  rw [← Psi_one (β := β) (s := s) (ω := ω), (word_Psi hn hω hs hc hS w hw' (one_mem_MS _)).1,
    mul_one, list_prod_idem (tA G q ω) (tA_idem hω) w]

/-- A polynomial of degree at most `L`, evaluated in any order, on a good basis vector. -/
theorem polyOp_vb (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {f : MvPolynomial (TVar G q) K}
    (hf : f.totalDegree ≤ L) (ord : (TVar G q →₀ ℕ) → List (TVar G q))
    (hord : ∀ m, ((ord m : List (TVar G q)) : Multiset (TVar G q)) = m.toMultiset) :
    polyOp ord (Tsh G q o β s ω) f (vb G q o K (cls G q o c))
      = Psi G q o β s ω c (MvPolynomial.aeval (tA G q ω) f) := by
  unfold polyOp
  rw [LinearMap.sum_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
  apply sum_congr rfl
  intro m hm
  rw [LinearMap.smul_apply, ← Algebra.smul_def, map_smul]
  congr 1
  have hlen : (ord m).length ≤ L := by
    rw [← Multiset.coe_card, hord, Finsupp.card_toMultiset]
    exact (MvPolynomial.le_totalDegree hm).trans hf
  have hS : ((ord m).toFinset.image Prod.fst).card ≤ L :=
    (card_image_le.trans (List.toFinset_card_le _)).trans hlen
  have hw' : ∀ i ∈ ord m, i.1 ∈ (ord m).toFinset.image Prod.fst :=
    fun i hi => mem_image_of_mem _ (List.mem_toFinset.2 hi)
  rw [← Psi_one (β := β) (s := s) (ω := ω),
    (word_Psi hn hω hs hc hS (ord m) hw' (one_mem_MS _)).1, mul_one]
  congr 1
  rw [← Multiset.prod_coe, ← Multiset.map_coe, hord, multiset_map_prod]

/-- The vertex step behind (4.5): at a good `c`, multiplication by `[B^T 1_v]` becomes the scalar
`ω^(β_v)` on elements supported on the edges at `v`. -/
theorem Psi_Bv (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (v : ι) (hL : (incE G v).card ≤ L)
    {P : GA G q K} (hP : P ∈ MS G q K (incE G v)) :
    Psi G q o β s ω c (AddMonoidAlgebra.single (Bv G q o v) 1 * P)
      = ep q ω (β v) • Psi G q o β s ω c P := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have hab : esupp G q (a + Bv G q o v) ⊆ incE G v :=
      (esupp_add G q _ _).trans (union_subset ha (esupp_Bv G q o v))
    have h1 := dd_vertex hn hs hc v ((card_le_card ha).trans hL) ((card_le_card hab).trans hL)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/Lemma42.lean · wm__gh_jkivilin_3d722297_4
    rw [AddMonoidAlgebra.single_mul_single, one_mul, Psi_single, Psi_single, one_smul, one_smul,
      add_comm (Bv G q o v) a, h1, dot_add, dot_single, ep_add hω,
      show c + (a + Bv G q o v) = (c + a) + cob G q o (Pi.single v 1) by rw [Bv, add_assoc],
      cls_add_cob, smul_smul, mul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [mul_smul_comm, map_smul, map_smul, hx, smul_comm]

private theorem wm__gh_jkivilin_3d722297_4 : True := trivial

theorem single_Bv (v : ι) :
    AddMonoidAlgebra.single (Bv G q o v) (1 : K)
      = ∏ e ∈ incE G v, xg G q K e ^ (Bv G q o v e).val := by
  simp_rw [xg, AddMonoidAlgebra.single_pow, one_pow]
  rw [AddMonoidAlgebra.prod_single, prod_const_one]
  congr 1
  funext e'
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, unitE, Pi.single_apply, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
  rw [sum_ite_eq]
  split_ifs with h
  · exact (ZMod.natCast_zmod_val _).symm
  · exact Bv_off G q o h

/-- The character identity at a vertex: `[B^T 1_v] ∏_e t_{e,y_e} = ω^(∑ B_{v,e} y_e) ∏_e t_{e,y_e}`. -/
theorem vertex_char (hω : IsPrimitiveRoot ω q) (v : ι) (y : ELab G q) :
    AddMonoidAlgebra.single (Bv G q o v) (1 : K) * ∏ e ∈ incE G v, tA G q ω (e, y e)
      = ep q ω (∑ e ∈ incE G v, Bv G q o v e * y e) • ∏ e ∈ incE G v, tA G q ω (e, y e) := by
  rw [single_Bv, ← prod_mul_distrib]
  have : ∀ e ∈ incE G v, xg G q K e ^ (Bv G q o v e).val * tA G q ω (e, y e)
      = ep q ω (Bv G q o v e * y e) • tA G q ω (e, y e) := by
    intro e _
    rw [tA, xpow_mul_tt hω (xg_pow_q e), ← ep_mul hω, mul_comm]
  rw [prod_congr rfl this, prod_smul_eq, ep_sum hω]

/-- **(4.5) applied to a forbidden tuple**: the vertex-clause violation vanishes on `v[c]`. -/
theorem Psi_vertex_zero (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q)
    (hs : XEquiv G q o s) {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (v : ι)
    (hL : (incE G v).card ≤ L) (y : ELab G q)
    (hy : ∑ e ∈ incE G v, Bv G q o v e * y e ≠ β v) :
    Psi G q o β s ω c (∏ e ∈ incE G v, tA G q ω (e, y e)) = 0 := by
  have hP : (∏ e ∈ incE G v, tA G q ω (e, y e)) ∈ MS G q K (incE G v) :=
    prod_induction _ (· ∈ MS G q K (incE G v)) (fun _ _ ha hb => mul_mem_MS ha hb)
      (one_mem_MS _) (fun e he => tA_mem_MS he)
  have h1 := Psi_Bv (β := β) hn hω hs hc v hL hP
  rw [vertex_char hω, map_smul] at h1
  have h2 : (ep q ω (∑ e ∈ incE G v, Bv G q o v e * y e) - ep q ω (β v)) •
      Psi G q o β s ω c (∏ e ∈ incE G v, tA G q ω (e, y e)) = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · exact absurd (ep_inj hω (sub_eq_zero.1 h)) hy
  · exact h

theorem card_incE (v : ι) : (incE G v).card = G.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  apply card_bij (fun e _ => e.1)
  · intro e he
    have hv : v ∈ (e : Sym2 ι) := (mem_filter.1 he).2
    rw [SimpleGraph.incidenceFinset, Set.mem_toFinset]
    exact ⟨e.2, hv⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e he
    rw [SimpleGraph.incidenceFinset, Set.mem_toFinset] at he
    exact ⟨⟨e, he.1⟩, mem_filter.2 ⟨mem_univ _, he.2⟩, rfl⟩

theorem card_clause_le {β : ι → ZMod q} {D : ℕ} (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    {C : Clause (TVar G q)} (hC : C ∈ tseitin G q o β) : C.card ≤ D := by
  rcases hC with ⟨e, rfl⟩ | ⟨e, a, a', hne, rfl⟩ | ⟨v, y, -, rfl⟩
  · refine card_image_le.trans ?_
    rw [card_univ, ZMod.card]; exact hqD
  · have h2 : 2 ≤ q := by
      have : ({a, a'} : Finset (ZMod q)).card ≤ Fintype.card (ZMod q) := card_le_univ _
      rw [card_pair hne, ZMod.card] at this; exact this
    refine (card_insert_le _ _).trans ?_
    rw [card_singleton]; omega
  · refine card_image_le.trans ?_
    rw [card_incE]; exact hdeg v

/-- Property 2 of Definition 3.1 on a good basis vector. -/
theorem kill_vb (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L D : ℕ} (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D) {c : ELab G q}
    (hc : XGood G q L s c) {C : Clause (TVar G q)} (hC : C ∈ tseitin G q o β) :
    polyOp canonOrd (Tsh G q o β s ω) (fC K C) (vb G q o K (cls G q o c)) = 0 := by
  have hn0 : 0 < Fintype.card ι := by omega
  have hdC : (fC K C).totalDegree ≤ L :=
    ((totalDegree_fC C).trans (card_clause_le hqD hdeg hC)).trans hDL
  rw [polyOp_vb hn0 hω hs hc hdC canonOrd (fun m => Multiset.coe_toList _), aeval_fC]
  rcases hC with ⟨e, rfl⟩ | ⟨e, a, a', hne, rfl⟩ | ⟨v, y, hy, rfl⟩
  · rw [edgePos, prod_image (fun a _ b _ h => by simpa using h)]
    simp only [ite_true]
    rw [prod_one_sub (fun a => tA G q ω (e, a)) (fun a b hab => tA_orth hω e hab) univ,
      sum_tA hω, sub_self, map_zero]
  · rw [edgePair, prod_pair (by simpa using hne)]
    simp only [Bool.false_eq_true, ite_false]
    rw [tA_orth hω e hne, map_zero]
  · rw [vertexCl, prod_image (fun a _ b _ h => by simp at h; exact h.1)]
    simp only [Bool.false_eq_true, ite_false]
    exact Psi_vertex_zero hn hω hs hc v ((le_of_eq (card_incE v)).trans
      ((hdeg v).trans hDL)) y hy

/-- **Property 1 of Definition 3.1.** -/
theorem setDep_U (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L D : ℕ} (hDL : D ≤ L) :
    ∀ u ∈ Usp G q o s K L, ∀ w w' : List (TVar G q), w.length ≤ D → w'.length ≤ D →
      w.toFinset = w'.toFinset →
      wordOp (Tsh G q o β s ω) w u = wordOp (Tsh G q o β s ω) w' u := by
  intro u hu w w' hw hw' hww
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w0, hw0⟩, rfl⟩ := hx
    have hc : cls G q o (Quotient.out w0) = w0 := QuotientAddGroup.out_eq' w0
    show wordOp _ w (vb G q o K w0) = wordOp _ w' (vb G q o K w0)
    rw [← hc, word_vb hn hω hs hw0 w (hw.trans hDL), word_vb hn hω hs hw0 w' (hw'.trans hDL), hww]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

/-- **Property 2 of Definition 3.1.** -/
theorem kill_U (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L D : ℕ} (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D) :
    ∀ C ∈ tseitin G q o β, ∀ u ∈ Usp G q o s K L,
      polyOp canonOrd (Tsh G q o β s ω) (fC K C) u = 0 := by
  intro C hC u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w0, hw0⟩, rfl⟩ := hx
    have hc : cls G q o (Quotient.out w0) = w0 := QuotientAddGroup.out_eq' w0
    show polyOp _ _ _ (vb G q o K w0) = 0
    rw [← hc]
    exact kill_vb hn hω hs hDL hqD hdeg hw0 hC
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-! ### The operator statements (4.4), (4.5), (4.6) in the paper's form -/

/-- Products of powers of shifts along a list of (edge, exponent) pairs, transferred. -/
theorem Xlist_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    (l : List (G.edgeSet × ℕ)) (hl : ∀ p ∈ l, p.1 ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
    (l.map (fun p => Xop G q o β s ω p.1 ^ p.2)).prod (Psi G q o β s ω c P)
        = Psi G q o β s ω c ((l.map (fun p => xg G q K p.1 ^ p.2)).prod * P) ∧
      (l.map (fun p => xg G q K p.1 ^ p.2)).prod * P ∈ MS G q K S := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, one_mul]; exact ⟨rfl, hP⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hp := hl p List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, h1,
        Xpow_Psi hn hω hs hc hS hp h2, List.map_cons, List.prod_cons, mul_assoc]
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      exact mul_mem_MS (xg_pow_mem_MS hp _) h2

theorem xg_list_prod (es : List G.edgeSet) :
    (es.map (fun e => xg G q K e ^ 1)).prod
      = AddMonoidAlgebra.single (es.map (unitE G q)).sum (1 : K) := by
  induction es with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons e es ih =>
    rw [List.map_cons, List.prod_cons, ih, pow_one, xg, AddMonoidAlgebra.single_mul_single,
      one_mul, List.map_cons, List.sum_cons]

/-- **(4.4).** At a good `c`, a sequence of unit shifts using at most `L` distinct edges
(repetitions allowed) maps `v[c]` to `ω^(β·d_c(a)) v[c + a]`, `a` the sum of the unit arrays. -/
theorem eq44 (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (es : List G.edgeSet)
    (hes : es.toFinset.card ≤ L) :
    (es.map (Xop G q o β s ω)).prod (vb G q o K (cls G q o c))
      = ep q ω (dot q β (dd s c (es.map (unitE G q)).sum))
          • vb G q o K (cls G q o (c + (es.map (unitE G q)).sum)) := by
  have h := (Xlist_Psi (β := β) hn hω hs hc hes (es.map (fun e => (e, 1)))
    (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact List.mem_toFinset.2 he) (one_mem_MS _)).1
  simp only [List.map_map, Function.comp_def, pow_one, mul_one] at h
  rw [← Psi_one (β := β) (s := s) (ω := ω), h]
  have h2 := xg_list_prod (K := K) (G := G) (q := q) es
  simp only [pow_one] at h2
  rw [h2, Psi_single, one_smul]

/-- (4.4), consequences: such products can be reordered on `v[c]`. -/
theorem eq44_perm (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {es es' : List G.edgeSet} (hp : es.Perm es')
    (hes : es.toFinset.card ≤ L) :
    (es.map (Xop G q o β s ω)).prod (vb G q o K (cls G q o c))
      = (es'.map (Xop G q o β s ω)).prod (vb G q o K (cls G q o c)) := by
  have hes' : es'.toFinset.card ≤ L := by rw [← List.toFinset_eq_of_perm _ _ hp]; exact hes
  rw [eq44 hn hω hs hc es hes, eq44 hn hω hs hc es' hes', (hp.map (unitE G q)).sum_eq]

/-- (4.4), consequences: `X_e^q` acts as the identity on `v[c]` (here `L ≥ 1`). -/
theorem eq44_pow_q (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) {c : ELab G q} (hc : XGood G q L s c) (e : G.edgeSet) :
    (Xop G q o β s ω e ^ q) (vb G q o K (cls G q o c)) = vb G q o K (cls G q o c) := by
  have hrep : (List.replicate q e).toFinset.card ≤ L := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd h (NeZero.ne q)
    · rw [List.toFinset_replicate_of_ne_zero (by omega), card_singleton]; exact hL
  have h := eq44 (β := β) hn hω hs hc (List.replicate q e) hrep
  rw [List.map_replicate, List.prod_replicate, List.map_replicate, List.sum_replicate] at h
  have hz : q • unitE G q e = 0 := by
    funext e'; simp [unitE, Pi.single_apply]
  rw [h, hz, dd_zero, dot_zero, ep_zero, one_smul, add_zero]

/-- To check an identity of linear maps on `U`, it suffices to check it on good basis vectors. -/
theorem U_ext {L : ℕ} {A B : Module.End K (Omega G q o → K)}
    (h : ∀ c, XGood G q L s c → A (vb G q o K (cls G q o c)) = B (vb G q o K (cls G q o c))) :
    ∀ u ∈ Usp G q o s K L, A u = B u := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w0, hw0⟩, rfl⟩ := hx
    have hc : cls G q o (Quotient.out w0) = w0 := QuotientAddGroup.out_eq' w0
    show A (vb G q o K w0) = B (vb G q o K w0)
    rw [← hc]; exact h _ hw0
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

/-- **(4.5).** For a vertex of degree at most `L`, `∏_{e ∋ v} X_e^(B_{v,e}) = ω^(β_v)` on `U`
(exponents represented in `{0, …, q-1}`; the product in the order of `(incE v).toList`). -/
theorem eq45 (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (v : ι) (hv : G.degree v ≤ L) :
    ∀ u ∈ Usp G q o s K L,
      (((incE G v).toList.map (fun e => (e, (Bv G q o v e).val))).map
        (fun p => Xop G q o β s ω p.1 ^ p.2)).prod u = ep q ω (β v) • u := by
  have hL : (incE G v).card ≤ L := (le_of_eq (card_incE v)).trans hv
  have hn0 : 0 < Fintype.card ι := by omega
  apply U_ext (B := ep q ω (β v) • (1 : Module.End K (Omega G q o → K)))
  intro c hc
  have h := (Xlist_Psi (β := β) hn0 hω hs hc hL
    ((incE G v).toList.map (fun e => (e, (Bv G q o v e).val)))
    (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact mem_toList.1 he) (one_mem_MS _)).1
  rw [← Psi_one (β := β) (s := s) (ω := ω), h, mul_one]
  have hprod : (((incE G v).toList.map (fun e => (e, (Bv G q o v e).val))).map
      (fun p => xg G q K p.1 ^ p.2)).prod = AddMonoidAlgebra.single (Bv G q o v) 1 := by
    rw [List.map_map, single_Bv]
    exact prod_map_toList _ _
  rw [hprod, ← mul_one (AddMonoidAlgebra.single (Bv G q o v) (1 : K)),
    Psi_Bv hn hω hs hc v hL (one_mem_MS _)]
  rfl

/-- **(4.6), orthogonality on `U`.** -/
theorem eq46_orth (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (e : G.edgeSet) {a b : ZMod q} (hab : a ≠ b) :
    ∀ u ∈ Usp G q o s K L, Tsh G q o β s ω (e, a) (Tsh G q o β s ω (e, b) u) = 0 := by
  have hS : ({e} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := Tsh G q o β s ω (e, a) * Tsh G q o β s ω (e, b)) (B := 0) (fun c hc => by
      rw [Module.End.mul_apply, ← Psi_one (β := β) (s := s) (ω := ω),
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/Lemma42.lean · wm__gh_jkivilin_3d722297_5
        Tsh_Psi hn hω hs hc hS (mem_singleton_self e) (one_mem_MS _),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self e)
          (mul_mem_MS (tA_mem_MS (mem_singleton_self e)) (one_mem_MS _)),
        ← mul_assoc, tA_orth hω e hab, zero_mul, map_zero, LinearMap.zero_apply])
  intro u hu
  exact hU u hu

/-- **(4.6), idempotence on `U`.** -/
theorem eq46_idem (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (i : TVar G q) :
    ∀ u ∈ Usp G q o s K L, Tsh G q o β s ω i (Tsh G q o β s ω i u) = Tsh G q o β s ω i u := by
  have hS : ({i.1} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := Tsh G q o β s ω i * Tsh G q o β s ω i) (B := Tsh G q o β s ω i) (fun c hc => by
      rw [Module.End.mul_apply, ← Psi_one (β := β) (s := s) (ω := ω),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self _) (one_mem_MS _),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self _)
          (mul_mem_MS (tA_mem_MS (mem_singleton_self _)) (one_mem_MS _)),
        ← mul_assoc, tA_idem hω])
  intro u hu
  exact hU u hu

/-- **(4.6), the projections for one edge sum to the identity on `U`.** -/
theorem eq46_sum (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (e : G.edgeSet) :
    ∀ u ∈ Usp G q o s K L, ∑ a : ZMod q, Tsh G q o β s ω (e, a) u = u := by
  have hS : ({e} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := ∑ a : ZMod q, Tsh G q o β s ω (e, a)) (B := 1) (fun c hc => by
      rw [LinearMap.sum_apply, ← Psi_one (β := β) (s := s) (ω := ω)]
      rw [sum_congr rfl (fun a _ => Tsh_Psi (i := (e, a)) hn hω hs hc hS (mem_singleton_self e)
        (one_mem_MS _))]
      rw [← map_sum, ← sum_mul, sum_tA hω, one_mul]
      rfl)
  intro u hu
  have := hU u hu
  rwa [LinearMap.sum_apply] at this

/-- **(4.6), `X_e T_{e,a} = ω^a T_{e,a}` on `U`.** -/
theorem eq46_shift (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (e : G.edgeSet) (a : ZMod q) :
    ∀ u ∈ Usp G q o s K L,
      Xop G q o β s ω e (Tsh G q o β s ω (e, a) u) = ep q ω a • Tsh G q o β s ω (e, a) u := by
  have hS : ({e} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := Xop G q o β s ω e * Tsh G q o β s ω (e, a))
    (B := ep q ω a • Tsh G q o β s ω (e, a)) (fun c hc => by
      rw [Module.End.mul_apply, LinearMap.smul_apply, ← Psi_one (β := β) (s := s) (ω := ω),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self e) (one_mem_MS _),
        Xop_Psi hn hω hs hc hS (mem_singleton_self e)
          (mul_mem_MS (tA_mem_MS (mem_singleton_self e)) (one_mem_MS _)),
        ← mul_assoc, mul_one, mul_one]
      have := x_mul_tt hω (xg_pow_q (K := K) e) a
      rw [show tA G q ω (e, a) = tt q ω (xg G q K e) a from rfl, this, map_smul])
  intro u hu
  exact hU u hu

/-! ### T5. `dim U ≥ dim V / 2` -/

theorem finrank_V : Module.finrank K (Omega G q o → K) = Fintype.card (Omega G q o) :=
  Module.finrank_fintype_fun_eq_card K

private theorem wm__gh_jkivilin_3d722297_5 : True := trivial

theorem finrank_U (L : ℕ) :
    Module.finrank K (Usp G q o s K L)
      = Fintype.card {w : Omega G q o // XGood G q L s (Quotient.out w)} := by
  unfold Usp
  have : (fun w : {w : Omega G q o // XGood G q L s (Quotient.out w)} => vb G q o K w.1)
      = (Pi.basisFun K (Omega G q o)) ∘ Subtype.val := by
    funext w; simp [vb, Pi.basisFun_apply]
  rw [this, finrank_span_eq_card ((Pi.basisFun K _).linearIndependent.comp _
    Subtype.val_injective)]

theorem card_good (hs : XEquiv G q o s) (L : ℕ) :
    (univ.filter (fun x => XGood G q L s x)).card
      = Nat.card (cobRange G q o)
        * Fintype.card {w : Omega G q o // XGood G q L s (Quotient.out w)} := by
  set t : Set (Omega G q o) := {w | XGood G q L s (Quotient.out w)} with ht
  have hpre : (QuotientAddGroup.mk ⁻¹' t : Set (ELab G q)) = {x | XGood G q L s x} := by
    ext x
    simp only [Set.mem_preimage, ht, Set.mem_setOf_eq]
    exact good_out_iff hs L x
  have h1 := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet (cobRange G q o) t)
  rw [Nat.card_prod, hpre] at h1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact h1

theorem card_ELab_eq :
    Fintype.card (ELab G q) = Fintype.card (Omega G q o) * Nat.card (cobRange G q o) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _

theorem half_dim (hs : XEquiv G q o s) (L : ℕ)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K (Usp G q o s K L) := by
  rw [finrank_V, finrank_U]
  rw [card_good hs, card_ELab_eq] at hhalf
  have hH : 0 < Nat.card (cobRange G q o) := Nat.card_pos
  have hH' : (0 : ℝ) < Nat.card (cobRange G q o) := by exact_mod_cast hH
  have : ((Fintype.card (Omega G q o) : ℕ) : ℝ)
      ≤ 2 * (Fintype.card {w : Omega G q o // XGood G q L s (Quotient.out w)} : ℝ) := by
    push_cast at hhalf
    nlinarith
  exact_mod_cast this

/-! ## T7. Lemma 4.2 for any graph -/

/-- **Xiao's Lemma 4.2 on an arbitrary finite simple graph.** If `s` satisfies (4.1) and at least
half of all edge labelings are good (4.2) with parameter `L`, then for every `D` with
`q ≤ D ≤ L` and every vertex degree at most `D`, the Tseitin CNF with any charge `β` has a local
evaluation through degree `D` on `V = K^Ω` (Definition 3.1), with `dim U ≥ dim V / 2`. Here `K` is
any field with an element `ω` of multiplicative order `q`, and the graph has at least two vertices.
Neither connectivity nor the value of the total charge is assumed. -/
theorem lemma42 (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (β : ι → ZMod q)
    (hs : XEquiv G q o s) {L D : ℕ} (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) D,
      0 < Module.finrank K (Omega G q o → K) ∧
      Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U := by
  have hn0 : 0 < Fintype.card ι := by omega
  refine ⟨⟨Tsh G q o β s ω, Usp G q o s K L, setDep_U hn0 hω hs hDL,
    fun C hC => (totalDegree_fC C).trans (card_clause_le hqD hdeg hC),
    kill_U hn hω hs hDL hqD hdeg⟩, ?_, half_dim hs L hhalf⟩
  rw [finrank_V]
  exact Fintype.card_pos

end Construction

/-! ## Side results: connectivity is implied; small graphs are vacuous; `n ≥ 2` is needed -/

section Side

open Classical

variable {G : SimpleGraph ι} [DecidableRel G.Adj] {q : ℕ} [NeZero q] {o : Orient ι}

/-- (4.1) forces connectivity when `q ≥ 2`: for a disconnected graph the indicator `g` of one
component has `B^T g = 0`, and (4.1) would make `g` constant. -/
theorem connected_of_XEquiv [Nonempty ι] (hq : 2 ≤ q) {s : ELab G q → ι → ZMod q}
    (hs : XEquiv G q o s) : G.Connected := by
  haveI : Fact (1 < q) := ⟨by omega⟩
  refine ⟨fun u w => ?_⟩
  by_contra huw
  let g : ι → ZMod q := fun i => if G.Reachable u i then 1 else 0
  have hcob : cob G q o g = 0 := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj i j := G.mem_edgeSet.1 he
      have hr : G.Reachable u i ↔ G.Reachable u j :=
        ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      have hij : g i = g j := by
        simp only [g]
        by_cases h : G.Reachable u i
        · rw [if_pos h, if_pos (hr.1 h)]
        · rw [if_neg h, if_neg (fun h' => h (hr.2 h'))]
      show cobVal q o g s(i, j) = 0
      rw [cobVal_mk, hij, sub_self, ite_self]
  obtain ⟨t, ht⟩ := hs 0 g
  rw [hcob, add_zero] at ht
  have hu := ht u
  have hw := ht w
  have hgu : g u = 1 := if_pos (SimpleGraph.Reachable.refl u)
  have hgw : g w = 0 := if_neg huw
  rw [hgu] at hu
  rw [hgw] at hw
  have ht0 : t = 0 := by linear_combination -hw
  have h10 : (1 : ZMod q) = 0 := by linear_combination -hu - ht0
  exact one_ne_zero h10

/-- A good labeling, with `L` at least the degree of some vertex, forces `n ≥ 20`: the
perturbation `a = B^T 1_v` gives `s(c + a) - s(c) = 1_v + const`, which is at distance `1` from
the constants (or `n - 1`). -/
theorem good_forces_large (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card ι) {s : ELab G q → ι → ZMod q}
    (hs : XEquiv G q o s) {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (v : ι)
    (hv : G.degree v ≤ L) : 20 ≤ Fintype.card ι := by
  haveI : Fact (1 < q) := ⟨by omega⟩
  have ha : (esupp G q (Bv G q o v)).card ≤ L :=
    ((card_le_card (esupp_Bv G q o v)).trans (le_of_eq (card_incE v))).trans hv
  obtain ⟨t, ht⟩ := hc _ ha
  obtain ⟨t', ht'⟩ := hs c (Pi.single v 1)
  have hfilt : univ.filter (fun i => s (c + Bv G q o v) i - s c i ≠ t)
      = univ.filter (fun i => (Pi.single v (1 : ZMod q) : ι → ZMod q) i + t' ≠ t) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [Bv, ht' i]
    constructor <;> intro h h' <;> apply h <;> linear_combination h'
  rw [hfilt] at ht
  have hnR : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  by_cases htt : t' = t
  · have h1 : univ.filter (fun i => (Pi.single v (1 : ZMod q) : ι → ZMod q) i + t' ≠ t) = {v} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, htt]
      by_cases hi : i = v
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi, hi]
    rw [h1, card_singleton] at ht
    have : (20 : ℝ) ≤ Fintype.card ι := by push_cast at ht; linarith
    exact_mod_cast this
  · exfalso
    have hsub : univ.erase v
        ⊆ univ.filter (fun i => (Pi.single v (1 : ZMod q) : ι → ZMod q) i + t' ≠ t) := by
      intro i hi
      rw [mem_erase] at hi
      simp [Pi.single_eq_of_ne hi.1, htt]
    have h3 := card_le_card hsub
    rw [card_erase_of_mem (mem_univ v), card_univ] at h3
    have h2 : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ Fintype.card ι / 20 :=
      le_trans (by exact_mod_cast h3) ht
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h2
    linarith

/-- **Small graphs are vacuous.** On a graph with `2 ≤ n < 20` vertices and `L` at least every
vertex degree (as `lemma42` requires), no labeling is good; so the hypothesis "half of all
labelings are good" fails, e.g. for the triangle and the 4-cycle. -/
theorem lemma42_vacuous_small (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card ι)
    (h20 : Fintype.card ι < 20) {s : ELab G q → ι → ZMod q} (hs : XEquiv G q o s) {L : ℕ}
    (hdeg : ∀ v, G.degree v ≤ L) :
    ¬ ((Fintype.card (ELab G q) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) := by
  obtain ⟨v⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hnone : univ.filter (fun x => XGood G q L s x) = ∅ := by
    apply filter_false_of_mem
    intro c _ hc
    have := good_forces_large hq hn hs hc v (hdeg v)
    omega
  rw [hnone, card_empty]
  have : (0 : ℝ) < Fintype.card (ELab G q) := by exact_mod_cast Fintype.card_pos
  push_cast
  linarith

/-- On a one-vertex graph with nonzero charge, every local evaluation of the Tseitin CNF has
`U = 0`: the vertex clause is the empty clause, with violation polynomial `1`. -/
theorem one_vertex_U_bot (hι : Fintype.card ι = 1) {K : Type} [Field K] {β : ι → ZMod q}
    (hβ : ∀ v, β v ≠ 0) {D : ℕ} {V : Type} [AddCommGroup V] [Module K V]
    (E : LocalEval K V (tseitin G q o β) D) : E.U = ⊥ := by
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 hι
  have hinc : incE G v = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ i j =>
      exact G.ne_of_adj (G.mem_edgeSet.1 he) ((hv i).trans (hv j).symm)
  have hC : (∅ : Clause (TVar G q)) ∈ tseitin G q o β := by
    refine Or.inr (Or.inr ⟨v, 0, ?_, ?_⟩)
    · rw [hinc, sum_empty]; exact (hβ v).symm
    · rw [vertexCl, hinc, image_empty]
  rw [eq_bot_iff]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/Lemma42.lean · wm__gh_jkivilin_3d722297_6
  intro u hu
  have h := E.kill _ hC u hu
  have h1 : fC K (∅ : Clause (TVar G q)) = 1 := by simp [fC]
  rw [h1] at h
  unfold polyOp at h
  rw [MvPolynomial.support_one, sum_singleton] at h
  simpa [canonOrd, wordOp] using h

/-- **The hypothesis `n ≥ 2` of `lemma42` cannot be dropped.** On one vertex, `s = 0` satisfies
(4.1), every labeling is good, yet with nonzero charge no local evaluation with
`dim U ≥ dim V / 2 > 0` exists. -/
theorem one_vertex_counterexample (hι : Fintype.card ι = 1) {K : Type} [Field K]
    {β : ι → ZMod q} (hβ : ∀ v, β v ≠ 0) (L D : ℕ) :
    XEquiv G q o (fun _ _ => 0) ∧
    (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L (fun _ _ => 0) x)).card : ℝ) ∧
    ¬ ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) D,
      0 < Module.finrank K (Omega G q o → K) ∧
      Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U := by
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 hι
  refine ⟨?_, ?_, ?_⟩
  · intro x g
    refine ⟨-g v, fun i => ?_⟩
    rw [hv i]; ring
  · have hall : univ.filter (fun x => XGood G q L (fun _ _ => (0 : ZMod q)) x) = univ := by
      apply filter_true_of_mem
      intro x _ a _
      refine ⟨0, ?_⟩
      simp
      positivity
    rw [hall, card_univ]
    have : (0 : ℝ) ≤ Fintype.card (ELab G q) := by positivity
    linarith
  · rintro ⟨E, h0, h1⟩
    rw [one_vertex_U_bot hι hβ E, finrank_bot] at h1
    omega

/-- Over a field, the violation polynomial of a clause has degree exactly its width. -/
theorem totalDegree_fC_eq {K Var : Type} [Field K] (C : Clause Var) :
    (fC K C).totalDegree = C.card ∧ fC K C ≠ 0 := by
  unfold fC
  induction C using Finset.induction_on with
  | empty => simp
  | @insert l C hl ih =>
    rw [prod_insert hl, card_insert_of_notMem hl]
    have h1 : (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1 : MvPolynomial Var K)
        ≠ 0 ∧ (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1 :
          MvPolynomial Var K).totalDegree = 1 := by
      have hd : (1 - MvPolynomial.X l.1 : MvPolynomial Var K).totalDegree = 1 := by
        rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt]
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X,
            MvPolynomial.totalDegree_one]
          exact Nat.zero_lt_one
      split_ifs
      · refine ⟨fun h => ?_, hd⟩
        rw [h, MvPolynomial.totalDegree_zero] at hd
        exact zero_ne_one hd
      · exact ⟨MvPolynomial.X_ne_zero _, MvPolynomial.totalDegree_X _⟩
    refine ⟨?_, mul_ne_zero h1.1 ih.2⟩
    rw [MvPolynomial.totalDegree_mul_of_isDomain h1.1 ih.2, h1.2, ih.1, add_comm]

private theorem wm__gh_jkivilin_3d722297_6 : True := trivial

theorem Bv_on [Fact (1 < q)] {v : ι} {e : G.edgeSet} (he : e ∈ incE G v) :
    Bv G q o v e ≠ 0 := by
  obtain ⟨e, hE⟩ := e
  have hv : v ∈ e := (mem_filter.1 he).2
  clear he
  revert hE hv
  induction e using Sym2.ind with
  | _ i j =>
    intro hE hv
    have hij : i ≠ j := G.ne_of_adj (G.mem_edgeSet.1 hE)
    show cobVal q o (Pi.single v 1) s(i, j) ≠ 0
    rw [cobVal_mk]
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · split_ifs <;> simp [Pi.single_apply, hij, hij.symm]
    · split_ifs <;> simp [Pi.single_apply, hij, hij.symm]

/-- The degree hypotheses of `lemma42` are forced by Definition 3.1 for the Tseitin CNF: an edge
forces `q ≤ D`, and (for `q ≥ 2`) every vertex degree is at most `D`. -/
theorem degree_hyps_necessary {K : Type} [Field K] {β : ι → ZMod q} {D : ℕ} {V : Type}
    [AddCommGroup V] [Module K V] (E : LocalEval K V (tseitin G q o β) D) :
    (Nonempty G.edgeSet → q ≤ D) ∧ (2 ≤ q → ∀ v, G.degree v ≤ D) := by
  constructor
  · rintro ⟨e⟩
    have h := E.deg _ (Or.inl ⟨e, rfl⟩)
    rw [(totalDegree_fC_eq _).1, edgePos,
      card_image_of_injective _ (fun a b h => (Prod.mk.inj (Prod.mk.inj h).1).2), card_univ,
      ZMod.card] at h
    exact h
  · intro hq v
    haveI : Fact (1 < q) := ⟨by omega⟩
    rcases (incE G v).eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [← card_incE, h0, card_empty]; exact Nat.zero_le _
    · have hB : Bv G q o v e0 ≠ 0 := Bv_on he0
      have hy : ∃ y : ELab G q, ∑ e ∈ incE G v, Bv G q o v e * y e ≠ β v := by
        by_contra hall
        push Not at hall
        have h0 := hall 0
        have h1 := hall (Pi.single e0 1)
        simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h0
        rw [sum_eq_single e0 (fun e _ he => by simp [Pi.single_apply, he])
          (fun h => absurd he0 h)] at h1
        simp only [Pi.single_eq_same, mul_one] at h1
        exact hB (h1.trans h0.symm)
      obtain ⟨y, hy⟩ := hy
      have h := E.deg _ (Or.inr (Or.inr ⟨v, y, hy, rfl⟩))
      rw [(totalDegree_fC_eq _).1, vertexCl,
        card_image_of_injective _ (fun a b h => (Prod.mk.inj (Prod.mk.inj h).1).1),
        card_incE] at h
      exact h

end Side

/-! ## The paper's form: `D = L`, and characteristic `p ∤ q` -/

section Corollaries

open Classical

variable {G : SimpleGraph ι} [DecidableRel G.Adj] {q : ℕ} [NeZero q] {o : Orient ι}

/-- `lemma42` with `D = L`, as in the paper ("local evaluation through degree `L`"). -/
theorem lemma42_L (hn : 2 ≤ Fintype.card ι) {K : Type} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω q) (β : ι → ZMod q) {s : ELab G q → ι → ZMod q}
    (hs : XEquiv G q o s) {L : ℕ} (hqL : q ≤ L) (hdeg : ∀ v, G.degree v ≤ L)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) L,
      0 < Module.finrank K (Omega G q o → K) ∧
      Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U :=
  lemma42 hn hω β hs le_rfl hqL hdeg hhalf

/-- **Lemma 4.2 in characteristic `p`.** For a prime `p` not dividing `q`, the field
`K = \overline{F_p}` (characteristic `p`) carries an element of order `q`, and the conclusion of
`lemma42` holds over it. -/
theorem lemma42_charP (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (hn : 2 ≤ Fintype.card ι)
    (β : ι → ZMod q) {s : ELab G q → ι → ZMod q} (hs : XEquiv G q o s) {L D : ℕ}
    (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    ∃ (K : Type) (_ : Field K), CharP K p ∧
      ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) D,
        0 < Module.finrank K (Omega G q o → K) ∧
        Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U := by
  haveI : NeZero (q : ZMod p) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpq⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) q
  haveI : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance,
    lemma42 hn hω β hs hDL hqD hdeg hhalf⟩

end Corollaries

end SP362

#print axioms SP362.lemma42
#print axioms SP362.lemma42_L
#print axioms SP362.lemma42_charP
#print axioms SP362.nu_diff
#print axioms SP362.dd_vertex
#print axioms SP362.word_Psi
#print axioms SP362.word_vb
#print axioms SP362.Psi_vertex_zero
#print axioms SP362.setDep_U
#print axioms SP362.kill_U
#print axioms SP362.half_dim
#print axioms SP362.polyOp_order_indep
#print axioms SP362.eq44
#print axioms SP362.eq44_perm
#print axioms SP362.eq44_pow_q
#print axioms SP362.eq45
#print axioms SP362.eq46_orth
#print axioms SP362.eq46_idem
#print axioms SP362.eq46_sum
#print axioms SP362.eq46_shift
#print axioms SP362.connected_of_XEquiv
#print axioms SP362.good_forces_large
#print axioms SP362.lemma42_vacuous_small
#print axioms SP362.one_vertex_counterexample
#print axioms SP362.totalDegree_fC_eq
#print axioms SP362.degree_hyps_necessary

-- End of pathfinding/sp362/lean/Lemma42.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_3d722297
