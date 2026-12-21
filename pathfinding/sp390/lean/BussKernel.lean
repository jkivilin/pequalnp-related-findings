import Mathlib

/-
  pathfinding/sp390/lean/BussKernel.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_9d8b177c.
-/

/-!
# The kernelization step behind hardness magnification for k-Vertex-Cover

Source of the context: Oliveira and Santhanam, "Hardness Magnification for Natural Problems"
(FOCS 2018), Theorem 7, whose proof simulates "a kernelization routine for k-Vertex-Cover" by
small constant-depth circuits; and Chen, Hirahara, Oliveira, Pich, Rajgopal, Santhanam, "Beyond
Natural Proofs: Hardness Magnification and Locality", Proposition 50, where that circuit has "a
single oracle gate of fan-in at most O((log n)^(4C))".

This file proves the standard high-degree kernelization for finite simple graphs:
`high G k` is the set of vertices of degree more than `k`, and `del G H` removes every edge
touching `H`.
* `high_subset_of_cover`: a vertex cover of size at most `k` contains every high-degree vertex.
* `cover_iff_kernel`: `G` has a vertex cover of size at most `k` iff there are at most `k`
  high-degree vertices and the rest has a vertex cover of size at most `k - |high|`.
* `card_edges_le_of_cover`, `kernel_edges_le`: the rest then has at most `k * (k - |high|)` edges.
* `card_support_le`: a graph has at most twice as many non-isolated vertices as edges.
* `cover_iff_small_kernel`: the kernel form of the decision problem.
* `technique_does_not_apply`: the logical skeleton of the locality barrier.
* `isCover_iff_isVertexCover`: `IsCover` is Mathlib's `SimpleGraph.IsVertexCover`.

Not formalized: circuits, their sizes and depths, the oracle gate, and every complexity-theoretic
consequence.
-/

namespace SP390

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` is a vertex cover of `G`. -/
def IsCover (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S

omit [Fintype V] [DecidableEq V] in
/-- `IsCover` agrees with Mathlib's `SimpleGraph.IsVertexCover` on the coerced set. -/
theorem isCover_iff_isVertexCover (G : SimpleGraph V) (S : Finset V) :
    IsCover G S ↔ G.IsVertexCover (↑S : Set V) := by
  simp [IsCover, SimpleGraph.IsVertexCover]

/-- The vertices of degree more than `k`. -/
def high (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  univ.filter (fun v => k < G.degree v)

/-- `G` without the edges that touch `H`. -/
def del (G : SimpleGraph V) (H : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v => G.Adj u v ∧ u ∉ H ∧ v ∉ H)

omit [Fintype V] [DecidableEq V] in
theorem del_adj (G : SimpleGraph V) (H : Finset V) (u v : V) :
    (del G H).Adj u v ↔ G.Adj u v ∧ u ∉ H ∧ v ∉ H := by
  simp only [del, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro h
    exact ⟨G.ne_of_adj h.1, Or.inl h⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : DecidableRel (del G H).Adj :=
  fun u v => decidable_of_iff _ (del_adj G H u v).symm

section Lemmas

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A vertex outside a vertex cover has all its neighbours inside, so its degree is at most the
size of the cover. -/
theorem degree_le_card_of_not_mem {S : Finset V} (hS : IsCover G S) {v : V} (hv : v ∉ S) :
    G.degree v ≤ S.card := by
  unfold SimpleGraph.degree
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  rcases hS v w hw with h | h
  · exact absurd h hv
  · exact h

/-- Every vertex cover of size at most `k` contains all vertices of degree more than `k`. -/
theorem high_subset_of_cover {S : Finset V} {k : ℕ} (hS : IsCover G S) (hk : S.card ≤ k) :
    high G k ⊆ S := by
  intro v hv
  by_contra hvS
  have h1 := degree_le_card_of_not_mem G hS hvS
  have h2 : k < G.degree v := (Finset.mem_filter.mp hv).2
  omega

/-- A graph of maximum degree `d` with a vertex cover `S` has at most `d * |S|` edges. -/
theorem card_edges_le_of_cover {S : Finset V} {d : ℕ} (hS : IsCover G S)
    (hd : ∀ v, G.degree v ≤ d) : G.edgeFinset.card ≤ d * S.card := by
  have hsub : G.edgeFinset ⊆ S.biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [Finset.mem_biUnion]
      rcases hS u v he with h | h
      · refine ⟨u, h, ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨he, Sym2.mem_mk_left u v⟩
      · refine ⟨v, h, ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨he, Sym2.mem_mk_right u v⟩
  calc G.edgeFinset.card ≤ (S.biUnion (fun v => G.incidenceFinset v)).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ S, G.degree v := by simp [SimpleGraph.card_incidenceFinset_eq_degree]
    _ ≤ ∑ _v ∈ S, d := Finset.sum_le_sum (fun v _ => hd v)
    _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Removing edges does not increase degrees. -/
theorem del_degree_le (H : Finset V) (v : V) : (del G H).degree v ≤ G.degree v := by
  unfold SimpleGraph.degree
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact ((del_adj G H v w).mp hw).1

/-- After removing the edges at the high-degree vertices, every degree is at most `k`. -/
theorem del_high_degree_le (k : ℕ) (v : V) : (del G (high G k)).degree v ≤ k := by
  by_cases hv : v ∈ high G k
  · have h0 : (del G (high G k)).degree v = 0 := by
      unfold SimpleGraph.degree
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ((del_adj G _ v w).mp hw).2.1 hv
    omega
  · have h1 := del_degree_le G (high G k) v
    have h2 : ¬ k < G.degree v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    omega

/-- The reduction: a vertex cover of size at most `k` exists iff there are at most `k`
high-degree vertices and the remaining graph has a vertex cover of size at most `k - |high|`. -/
theorem cover_iff_kernel (k : ℕ) :
    (∃ S, IsCover G S ∧ S.card ≤ k) ↔
      (high G k).card ≤ k ∧
        ∃ S', IsCover (del G (high G k)) S' ∧ S'.card ≤ k - (high G k).card := by
  constructor
  · rintro ⟨S, hS, hk⟩
    have hsub := high_subset_of_cover G hS hk
    have hcard : (high G k).card ≤ S.card := Finset.card_le_card hsub
    refine ⟨by omega, S \ high G k, ?_, ?_⟩
    · intro u v huv
      obtain ⟨hadj, hu, hv⟩ := (del_adj G _ u v).mp huv
      rcases hS u v hadj with h | h
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨h, hu⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨h, hv⟩)
    · rw [Finset.card_sdiff_of_subset hsub]
      omega
  · rintro ⟨hH, S', hS', hk'⟩
    refine ⟨S' ∪ high G k, ?_, ?_⟩
    · intro u v huv
      by_cases hu : u ∈ high G k
      · exact Or.inl (Finset.mem_union_right _ hu)
      by_cases hv : v ∈ high G k
      · exact Or.inr (Finset.mem_union_right _ hv)
      rcases hS' u v ((del_adj G _ u v).mpr ⟨huv, hu, hv⟩) with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Finset.mem_union_left _ h)
    · have := Finset.card_union_le S' (high G k)
      omega

/-- In the positive case the remaining graph has at most `k * (k - |high|)` edges. -/
theorem kernel_edges_le (k : ℕ) {S' : Finset V} (hS' : IsCover (del G (high G k)) S')
    (hk' : S'.card ≤ k - (high G k).card) :
    (del G (high G k)).edgeFinset.card ≤ k * (k - (high G k).card) := by
  have h := card_edges_le_of_cover (del G (high G k)) hS' (del_high_degree_le G k)
  exact h.trans (Nat.mul_le_mul_left k hk')

omit [DecidableEq V] in
/-- A graph has at most twice as many vertices of positive degree as edges. -/
theorem card_support_le : (univ.filter (fun v => 0 < G.degree v)).card ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc (univ.filter (fun v => 0 < G.degree v)).card
      = ∑ _v ∈ univ.filter (fun v => 0 < G.degree v), 1 := by simp
    _ ≤ ∑ v ∈ univ.filter (fun v => 0 < G.degree v), G.degree v :=
        Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v, G.degree v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- The kernel form: the instance is decided by the number of high-degree vertices, the number of
remaining edges, and one vertex-cover question about a graph with at most `k * k` edges. The
edge-bound conjunct is implied by the other two (`kernel_edges_le`); it is stated because it is the
rejection test of the kernelization, which lets the last question be asked only of small graphs. -/
theorem cover_iff_small_kernel (k : ℕ) :
    (∃ S, IsCover G S ∧ S.card ≤ k) ↔
      (high G k).card ≤ k ∧
        (del G (high G k)).edgeFinset.card ≤ k * (k - (high G k).card) ∧
          ∃ S', IsCover (del G (high G k)) S' ∧ S'.card ≤ k - (high G k).card := by
  rw [cover_iff_kernel G k]
  constructor
  · rintro ⟨hH, S', hS', hk'⟩
    exact ⟨hH, kernel_edges_le G k hS' hk', S', hS', hk'⟩
  · rintro ⟨hH, _, h⟩
    exact ⟨hH, h⟩

/-- The kernel has at most `k * k` edges and at most `2 * k * k` non-isolated vertices. -/
theorem kernel_size (k : ℕ) {S' : Finset V} (hS' : IsCover (del G (high G k)) S')
    (hk' : S'.card ≤ k - (high G k).card) :
    (del G (high G k)).edgeFinset.card ≤ k * k ∧
      (univ.filter (fun v => 0 < (del G (high G k)).degree v)).card ≤ 2 * (k * k) := by
  have h1 := kernel_edges_le G k hS' hk'
  have h2 : k * (k - (high G k).card) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le _ _)
  have h3 := card_support_le (del G (high G k))
  exact ⟨h1.trans h2, by omega⟩

end Lemmas

/-- The logical skeleton of the locality barrier: if a technique, whenever it applies to a problem,
excludes every circuit of the class with oracle gates, for every oracle, while the problem has such
a circuit for some oracle, then the technique does not apply to the problem. -/
theorem technique_does_not_apply {Oracle Problem : Type*} (applies : Problem → Prop)
    (hasLocalCircuit : Oracle → Problem → Prop) (P : Problem)
    (localizes : applies P → ∀ O, ¬ hasLocalCircuit O P)
    (upper : ∃ O, hasLocalCircuit O P) : ¬ applies P := by
  intro h
  obtain ⟨O, hO⟩ := upper
  exact localizes h O hO

/-! ### Small checks on the triangle -/

section Sanity

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Decidable (IsCover G S) := by
  unfold IsCover
  infer_instance

example : ∃ S : Finset (Fin 3), IsCover (⊤ : SimpleGraph (Fin 3)) S ∧ S.card ≤ 2 := by decide
example : ¬ ∃ S : Finset (Fin 3), IsCover (⊤ : SimpleGraph (Fin 3)) S ∧ S.card ≤ 1 := by decide
example : high (⊤ : SimpleGraph (Fin 3)) 1 = Finset.univ := by decide
example : high (⊤ : SimpleGraph (Fin 3)) 2 = ∅ := by decide

end Sanity

end SP390

#print axioms SP390.high_subset_of_cover
#print axioms SP390.card_edges_le_of_cover
#print axioms SP390.del_high_degree_le
#print axioms SP390.cover_iff_kernel
#print axioms SP390.kernel_edges_le
#print axioms SP390.card_support_le
#print axioms SP390.cover_iff_small_kernel
#print axioms SP390.kernel_size
#print axioms SP390.technique_does_not_apply
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp390/lean/BussKernel.lean · wm__gh_jkivilin_9d8b177c_1
#print axioms SP390.isCover_iff_isVertexCover

-- End of pathfinding/sp390/lean/BussKernel.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_9d8b177c
