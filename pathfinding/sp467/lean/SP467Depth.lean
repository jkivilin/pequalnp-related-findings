import PEqualNP.Defs.ProofComplexityLin

/-
  pathfinding/sp467/lean/SP467Depth.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7b365a01.
-/

/-!
# SP467 draft: depth of a Res(⊕) derivation in list form

A draft for a definitions ruling, not a recorded definition. A list-form derivation does not say
which earlier lines a line was obtained from, so depth is defined through labels: every line
carries a number, an upper bound on the length of the longest chain of resolution steps below it.
Axioms may carry any label, a resolvent carries more than both premises, and a semantic weakening
carries at least the label of its premise (weakening is free: in the top-down reading as a parity
decision DAG a node's system may be any consequence of its parent's system and the answer).
-/

namespace SP467

open PEqualNP.ProofComplexity

/-- A Res(⊕) derivation, newest line first, whose lines carry depth labels. -/
inductive IsLinDerivationD {V : Type} [DecidableEq V] (F : Set (LinClause V)) :
    List (LinClause V × ℕ) → Prop
  | nil : IsLinDerivationD F []
  | ax {π : List (LinClause V × ℕ)} {C : LinClause V} (d : ℕ) :
      IsLinDerivationD F π → C ∈ F → IsLinDerivationD F ((C, d) :: π)
  | res {π : List (LinClause V × ℕ)} {C D R : LinClause V} {c d e : ℕ} :
      IsLinDerivationD F π → (C, c) ∈ π → (D, d) ∈ π → IsLinResolvent C D R →
      c + 1 ≤ e → d + 1 ≤ e → IsLinDerivationD F ((R, e) :: π)
  | weak {π : List (LinClause V × ℕ)} {C D : LinClause V} {c e : ℕ} :
      IsLinDerivationD F π → (C, c) ∈ π → (∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D) →
      c ≤ e → IsLinDerivationD F ((D, e) :: π)

/-- `π` is a Res(⊕) refutation of the CNF `F` of depth at most `d`: its lines can be labelled so
that the empty line gets a label at most `d`. The size is still `π.length`. -/
def IsLinRefutationDepth {V : Type} [DecidableEq V] (F : Set (Clause V)) (π : List (LinClause V))
    (d : ℕ) : Prop :=
  ∃ σ : List (LinClause V × ℕ), σ.map Prod.fst = π ∧
    IsLinDerivationD ((fun C => linOfClause C) '' F) σ ∧ ∃ e ≤ d, ((∅ : LinClause V), e) ∈ σ

/-- Forgetting the labels gives a derivation of the recorded definition. -/
theorem erase_labels {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {σ : List (LinClause V × ℕ)} (h : IsLinDerivationD F σ) :
    IsLinDerivation F (σ.map Prod.fst) := by
  induction h with
  | nil => exact IsLinDerivation.nil
  | ax d _ hC ih => exact IsLinDerivation.ax ih hC
  | res _ hC hD hR _ _ ih =>
      exact IsLinDerivation.res ih (List.mem_map_of_mem (f := Prod.fst) hC)
        (List.mem_map_of_mem (f := Prod.fst) hD) hR
  | weak _ hC himp _ ih =>
      exact IsLinDerivation.weak ih (List.mem_map_of_mem (f := Prod.fst) hC) himp

/-- Forgetting the labels keeps the number of lines. -/
theorem erase_length {V : Type} (σ : List (LinClause V × ℕ)) :
    (σ.map Prod.fst).length = σ.length := List.length_map ..

/-- A depth-bounded refutation is a refutation. -/
theorem refutation_of_depth {V : Type} [DecidableEq V] {F : Set (Clause V)}
    {π : List (LinClause V)} {d : ℕ} (h : IsLinRefutationDepth F π d) : IsLinRefutation F π := by
  obtain ⟨σ, rfl, hσ, e, _, he⟩ := h
  exact ⟨erase_labels hσ, List.mem_map_of_mem (f := Prod.fst) he⟩

/-- Every derivation can be labelled with labels below its length: depth is at most size. -/
theorem exists_labels {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} (h : IsLinDerivation F π) :
    ∃ σ : List (LinClause V × ℕ), σ.map Prod.fst = π ∧ IsLinDerivationD F σ ∧
      ∀ p ∈ σ, p.2 < π.length := by
  induction h with
  | nil => exact ⟨[], rfl, IsLinDerivationD.nil, by simp⟩
  | @ax π C _ hC ih =>
      obtain ⟨σ, rfl, hσ, hb⟩ := ih
      refine ⟨(C, 0) :: σ, rfl, IsLinDerivationD.ax 0 hσ hC, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · have := hb p hp; simp only [List.length_cons, List.length_map] at this ⊢; omega
  | @res π C D R _ hC hD hR ih =>
      obtain ⟨σ, rfl, hσ, hb⟩ := ih
      obtain ⟨⟨C', c⟩, hc, rfl⟩ := List.mem_map.mp hC
      obtain ⟨⟨D', d⟩, hd, rfl⟩ := List.mem_map.mp hD
      have h1 := hb _ hc
      have h2 := hb _ hd
      simp only [List.length_map] at h1 h2
      refine ⟨(R, σ.length) :: σ, rfl, IsLinDerivationD.res hσ hc hd hR (by omega) (by omega), ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · have := hb p hp; simp only [List.length_cons, List.length_map] at this ⊢; omega
  | @weak π C D _ hC himp ih =>
      obtain ⟨σ, rfl, hσ, hb⟩ := ih
      obtain ⟨⟨C', c⟩, hc, rfl⟩ := List.mem_map.mp hC
      have h1 := hb _ hc
      simp only [List.length_map] at h1
      refine ⟨(D, σ.length) :: σ, rfl, IsLinDerivationD.weak hσ hc himp (by omega), ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · have := hb p hp; simp only [List.length_cons, List.length_map] at this ⊢; omega

/-- Depth is at most size: a refutation of `S` lines is a refutation of depth at most `S`. -/
theorem depth_le_size {V : Type} [DecidableEq V] {F : Set (Clause V)} {π : List (LinClause V)}
    (h : IsLinRefutation F π) : IsLinRefutationDepth F π π.length := by
  obtain ⟨σ, hmap, hσ, hb⟩ := exists_labels h.1
  obtain ⟨⟨E, e⟩, he, hE⟩ := List.mem_map.mp (hmap ▸ h.2)
  simp only at hE; subst hE
  exact ⟨σ, hmap, hσ, e, le_of_lt (hb _ he), he⟩

end SP467

#print axioms SP467.refutation_of_depth
#print axioms SP467.depth_le_size

-- End of pathfinding/sp467/lean/SP467Depth.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7b365a01
