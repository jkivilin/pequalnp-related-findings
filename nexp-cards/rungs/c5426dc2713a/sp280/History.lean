import Mathlib

/-
  nexp-cards/rungs/c5426dc2713a/sp280/History.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_0a0c5677.
-/

/-!
Card c5426dc2713a. The finite history model, machine-checked.

`rej w z` : message `w` is rejected on tape `z` (one side of a paired verifier).
A history of length `t` : rows `w i` and blocks `B i` (`i < t`), every block nonempty,
row `i` passes every tape of every earlier block, block `i` rejects every row `j ≤ i`
on at least half of its tapes.
-/
open Finset

namespace SP280

variable {W Z : Type*} [DecidableEq Z] (rej : W → Z → Prop) [∀ w, DecidablePred (rej w)]

def passAll (B : Finset Z) (w : W) : Prop := ∀ z ∈ B, ¬ rej w z

def half (B : Finset Z) (w : W) : Prop := B.card ≤ 2 * (B.filter (rej w)).card

def Hist (t : ℕ) (w : ℕ → W) (B : ℕ → Finset Z) : Prop :=
  (∀ i < t, (B i).Nonempty) ∧ (∀ i < t, ∀ j < i, passAll rej (B j) (w i)) ∧
    (∀ i < t, ∀ j ≤ i, half rej (B i) (w j))

/-- `F t` : a history of length `t` exists. -/
def F (t : ℕ) : Prop := ∃ w B, Hist rej t w B

/-- `E t` : some history of length `t` has a further row passing all its blocks. -/
def E (t : ℕ) : Prop := ∃ w B, ∃ s : W, Hist rej t w B ∧ ∀ j < t, passAll rej (B j) s

theorem half_rejects {B : Finset Z} {w : W} (hB : B.Nonempty) (h : half rej B w) :
    ∃ z ∈ B, rej w z := by
  unfold half at h
  have hpos : 0 < (B.filter (rej w)).card := by
    have := hB.card_pos
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hz
  exact ⟨z, hz.1, hz.2⟩

/-- A history has at most as many rows as there are tapes. -/
theorem hist_le_tapes [Fintype Z] {t : ℕ} {w : ℕ → W} {B : ℕ → Finset Z}
    (h : Hist rej t w B) : t ≤ Fintype.card Z := by
  obtain ⟨hne, hpass, hhalf⟩ := h
  have hex : ∀ i : Fin t, ∃ z ∈ B i, rej (w i) z := fun i =>
    half_rejects rej (hne i i.2) (hhalf i i.2 i le_rfl)
  choose b hbB hbr using hex
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hne'
    rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hlt
    · exact hpass j j.2 i hlt (b i) (hbB i) (hij ▸ hbr j)
    · exact hpass i i.2 j hlt (b j) (hbB j) (hij ▸ hbr i)
  simpa using Fintype.card_le_of_injective b hinj

/-- A history has at most as many rows as there are messages. -/
theorem hist_le_rows [Fintype W] {t : ℕ} {w : ℕ → W} {B : ℕ → Finset Z}
    (h : Hist rej t w B) : t ≤ Fintype.card W := by
  obtain ⟨hne, hpass, hhalf⟩ := h
  have hinj : Function.Injective (fun i : Fin t => w i) := by
    intro i j hij
    simp only at hij
    by_contra hne'
    rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hlt
    · obtain ⟨z, hz, hr⟩ := half_rejects rej (hne i i.2) (hhalf i i.2 i le_rfl)
      exact hpass j j.2 i hlt z hz (hij ▸ hr)
    · obtain ⟨z, hz, hr⟩ := half_rejects rej (hne j j.2) (hhalf j j.2 j le_rfl)
      exact hpass i i.2 j hlt z hz (hij ▸ hr)
  simpa using Fintype.card_le_of_injective _ hinj

/-- Always: a longer history gives a survivor of the shorter one. -/
theorem F_succ_E (t : ℕ) (h : F rej (t+1)) : E rej t := by
  obtain ⟨w, B, hne, hpass, hhalf⟩ := h
  refine ⟨w, B, w t, ⟨fun i hi => hne i (by omega), fun i hi j hj => hpass i (by omega) j hj,
    fun i hi j hj => hhalf i (by omega) j hj⟩, fun j hj => hpass t (by omega) j hj⟩

/-- With a perfect row (YES side): every history has a survivor. -/
theorem F_E_of_perfect (s : W) (hs : ∀ z, ¬ rej s z) (t : ℕ) (h : F rej t) : E rej t := by
  obtain ⟨w, B, hH⟩ := h
  exact ⟨w, B, s, hH, fun j _ z _ => hs z⟩

/-- NO side: if every set of at most `T` rows has a nonempty block rejecting each of them on
half of its tapes (the sampling step), a survivor extends the history. -/
theorem E_F_succ [DecidableEq W] (T : ℕ)
    (dense : ∀ S : Finset W, S.card ≤ T → ∃ Bn : Finset Z, Bn.Nonempty ∧ ∀ w ∈ S, half rej Bn w)
    (t : ℕ) (ht : t + 1 ≤ T) (h : E rej t) : F rej (t+1) := by
  obtain ⟨w, B, s, ⟨hne, hpass, hhalf⟩, hs⟩ := h
  let w' : ℕ → W := Function.update w t s
  obtain ⟨Bn, hBn, hBh⟩ := dense ((Finset.range (t+1)).image w')
    (le_trans Finset.card_image_le (by simpa using ht))
  refine ⟨w', Function.update B t Bn, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hit : i = t
    · subst hit; simpa using hBn
    · rw [Function.update_of_ne hit]; exact hne i (by omega)
  · intro i hi j hj
    have hjt : j ≠ t := by omega
    rw [Function.update_of_ne hjt]
    by_cases hit : i = t
    · subst hit
      simp only [w', Function.update_self]
      exact hs j hj
    · simp only [w', Function.update_of_ne hit]
      exact hpass i (by omega) j hj
  · intro i hi j hj
    by_cases hit : i = t
    · subst hit
      rw [Function.update_self]
      exact hBh _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
    · have hjt : j ≠ t := by omega
      rw [Function.update_of_ne hit]
      simp only [w', Function.update_of_ne hjt]
      exact hhalf i (by omega) j hj

/-- NO side: if no history of length `T` exists, some `t < T` has `F t` and not `E t`. -/
theorem last_feasible [DecidableEq W] [Inhabited W] (T : ℕ)
    (dense : ∀ S : Finset W, S.card ≤ T → ∃ Bn : Finset Z, Bn.Nonempty ∧ ∀ w ∈ S, half rej Bn w)
    (hT : ¬ F rej T) : ∃ t < T, F rej t ∧ ¬ E rej t := by
  by_contra hcon
  have hall : ∀ t ≤ T, F rej t := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ => default, fun _ => ∅, by simp [Hist]⟩
    | succ t ih =>
      intro ht
      have hF := ih (by omega)
      have hE : E rej t := by
        by_contra hE
        exact hcon ⟨t, by omega, hF, hE⟩
      exact E_F_succ rej T dense t ht hE
  exact hT (hall T le_rfl)

/-- YES side: `F t` and not `E t` never holds. -/
theorem never_on_yes (s : W) (hs : ∀ z, ¬ rej s z) (t : ℕ) : ¬ (F rej t ∧ ¬ E rej t) :=
  fun h => h.2 (F_E_of_perfect rej s hs t h.1)

end SP280

#print axioms SP280.hist_le_tapes
#print axioms SP280.hist_le_rows
#print axioms SP280.last_feasible
#print axioms SP280.never_on_yes

-- End of nexp-cards/rungs/c5426dc2713a/sp280/History.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_0a0c5677
