import SP271.Census
import SP271.Table
import PEqualNP.Defs.Classes

/-
  machine-kit/SP271/CensusCard.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_bad7d08b.
-/

/-!
# The uniform census verifier (hub card ec9782f7518a), proved outright

For every `L` in NEXP the census relation `Rc` is decidable in polynomial time; for the census `x` that writes
`|S|` there is a passing transcript within the size bound; and every passing transcript starts with the exact
membership table of `L` at length `n`.
-/

namespace SP271

open PEqualNP.Library PEqualNP.MetaComplexity

theorem map_false (l : List Bool) : l.map (fun _ => false) = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.replicate_succ, ih]

variable (fR : List Bool × List Bool → Bool) (k : ℕ)

/-- Soundness: with the true count in `x`, a passing transcript starts with the membership table. -/
theorem census_sound (L : Language Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ fR (x, w) = true)
    (n : ℕ) (S : Finset (Fin n → Bool)) (hS : ∀ y, y ∈ S ↔ List.ofFn y ∈ L)
    (x w : List Bool) (hx : x.length = n + 1) (hc : val x = S.card) (hR : (x, w) ∈ Rc fR k) :
    2 ^ n ≤ w.length ∧ ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
      ∀ y, tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U := by
  have hn : x.tail.length = n := by simp [hx]
  obtain ⟨h1, h2, h3⟩ := (cdecS_iff fR k x w).mp hR
  rw [map_false, hn] at h2 h3
  rw [hn] at h1
  have hTlen : (w.take (2 ^ n)).length = 2 ^ n := by simp [h1]
  refine ⟨h1, Finset.univ.filter (fun y => (w.take (2 ^ n)).getD (tableIndex y) false = true),
    ?_, ?_, ?_⟩
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    have hi : tableIndex y < (w.take (2 ^ n)).length := by rw [hTlen]; exact tableIndex_lt y
    have hb : (w.take (2 ^ n))[tableIndex y] = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hy'
      simpa using hy'
    obtain ⟨w0, hw0, hf⟩ := run2_sound fR _ _ _ _ _ h2 (tableIndex y) hi hb
    rw [incS_iter_tableIndex] at hf
    rw [hS, hL]
    refine ⟨w0, ?_, hf⟩
    rw [bdOf_length] at hw0
    rw [List.length_ofFn]
    have := min_le_left (2 ^ (n ^ k)) w.length
    omega
  · have hv := run2_val fR (bdOf k n w) (w.take (2 ^ n)) (w.drop (2 ^ n))
      (List.replicate n false) x
    rw [(isZeroS_iff _).mp h3] at hv
    rw [card_rows n _ hTlen, ← hc]
    omega
  · intro y
    simp [tableFun]

theorem foldr_pr_length_le (B : ℕ) : ∀ ws : List (List Bool), (∀ u ∈ ws, u.length ≤ B) →
    (ws.foldr pr []).length ≤ ws.length * (2 * B + 1)
  | [], _ => by simp
  | u :: ws, h => by
      have h1 := h u (by simp)
      have h2 := foldr_pr_length_le B ws (fun v hv => h v (by simp [hv]))
      simp only [List.foldr_cons, pr_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem getElem_length_le_foldr : ∀ (ws : List (List Bool)) (i : ℕ) (h : i < ws.length),
    ws[i].length ≤ (ws.foldr pr []).length
  | [], i, h => by simp at h
  | u :: ws, 0, _ => by simp [pr_length]; omega
  | u :: ws, i + 1, h => by
      have := getElem_length_le_foldr ws i (by simpa using h)
      simp only [List.getElem_cons_succ, List.foldr_cons, pr_length]
      omega

theorem mul_ge_add (Q P : ℕ) (hQ : 1 ≤ Q) (hP : 1 ≤ P) : Q + P ≤ Q * P + 1 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hQ
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hP
  nlinarith [Nat.zero_le (q * p)]

theorem size_arith (n k : ℕ) (hn : 2 ≤ n) :
    2 ^ n + 2 ^ n * (2 * (2 ^ (n ^ k) + k) + 1) ≤ 2 ^ ((n + 1) ^ (k + 2)) + (k + 2) := by
  have hE1 : k < n ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn k)
  have hE2 : n ^ k < 2 ^ (n ^ k) := Nat.lt_two_pow_self
  have h1 : 1 + (2 * (2 ^ (n ^ k) + k) + 1) ≤ 4 * 2 ^ (n ^ k) := by omega
  have h2 : 2 ^ n + 2 ^ n * (2 * (2 ^ (n ^ k) + k) + 1) ≤ 2 ^ (n + (n ^ k + 2)) := by
    calc 2 ^ n + 2 ^ n * (2 * (2 ^ (n ^ k) + k) + 1)
        = 2 ^ n * (1 + (2 * (2 ^ (n ^ k) + k) + 1)) := by ring
      _ ≤ 2 ^ n * (4 * 2 ^ (n ^ k)) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (n + (n ^ k + 2)) := by rw [pow_add, pow_add]; ring
  have h3 : n + (n ^ k + 2) ≤ (n + 1) ^ (k + 2) := by
    have a1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have a2 : (n + 1) ^ (k + 2) = (n + 1) ^ k * ((n + 1) * (n + 1)) := by ring
    have a3 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
    have a4 : n + 4 ≤ (n + 1) * (n + 1) := by nlinarith
    have a5 := mul_ge_add ((n + 1) ^ k) ((n + 1) * (n + 1)) (by omega) (by omega)
    rw [a2]
    omega
  have h4 : 2 ^ (n + (n ^ k + 2)) ≤ 2 ^ ((n + 1) ^ (k + 2)) := Nat.pow_le_pow_right (by omega) h3
  omega

/-- Completeness: the true census has a passing transcript within the size bound. -/
theorem census_complete (L : Language Bool)
    (hL : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ fR (x, w) = true)
    (n : ℕ) (hn : 2 ≤ n) (S : Finset (Fin n → Bool)) (hS : ∀ y, y ∈ S ↔ List.ofFn y ∈ L) :
    ∃ x : List Bool, x.length = n + 1 ∧ val x = S.card ∧
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ (k + 2)) + (k + 2) ∧ (x, w) ∈ Rc fR k := by
  classical
  have hcard : S.card < 2 ^ (n + 1) := by
    have h := Finset.card_le_univ S
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    rw [pow_succ]
    have : 0 < 2 ^ n := Nat.pos_of_ne_zero (by simp)
    omega
  obtain ⟨x, hx, hv⟩ := exists_val (n + 1) S.card hcard
  have hrow : ∀ i : ℕ, (incS^[i] (List.replicate n false)).length = n := fun i => by
    simpa using (incS_iter (List.replicate n false) i).1
  let T : List Bool :=
    (List.range (2 ^ n)).map (fun i => decide (incS^[i] (List.replicate n false) ∈ L))
  let ws : List (List Bool) := (List.range (2 ^ n)).map (fun i =>
    if h : incS^[i] (List.replicate n false) ∈ L then Classical.choose ((hL _).mp h) else [])
  have hTlen : T.length = 2 ^ n := by simp [T]
  have hwslen : ws.length = 2 ^ n := by simp [ws]
  have hws : ∀ u ∈ ws, u.length ≤ 2 ^ (n ^ k) + k := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    by_cases h : incS^[i] (List.replicate n false) ∈ L
    · rw [dif_pos h]
      exact (Classical.choose_spec ((hL _).mp h)).1.trans (le_of_eq (by rw [hrow i]))
    · rw [dif_neg h]; simp
  have hn' : x.tail.length = n := by simp [hx]
  refine ⟨x, hx, hv, T ++ ws.foldr pr [], ?_, ?_⟩
  · have h1 := foldr_pr_length_le (2 ^ (n ^ k) + k) ws hws
    have h2 := size_arith n k hn
    rw [List.length_append, hTlen, hx]
    rw [hwslen] at h1
    omega
  · show cdecS fR k (pr x (T ++ ws.foldr pr [])) = true
    rw [cdecS_iff, map_false, hn', List.take_left' hTlen, List.drop_left' hTlen]
    have hrun : (run2 fR (bdOf k n (T ++ ws.foldr pr [])) T (ws.foldr pr [])
        (List.replicate n false) x).1 = true := by
      refine run2_complete fR _ T ws _ x (by rw [hwslen, hTlen]) ?_
      intro i h1 h2 hb
      have hi : i < 2 ^ n := by rwa [hTlen] at h1
      have hmem : incS^[i] (List.replicate n false) ∈ L := by
        simpa [T] using hb
      have hwi : ws[i] = Classical.choose ((hL _).mp hmem) := by
        simp [ws, hmem]
      have hspec := Classical.choose_spec ((hL _).mp hmem)
      have h5 : (Classical.choose ((hL _).mp hmem)).length ≤ 2 ^ (n ^ k) + k :=
        hspec.1.trans (le_of_eq (by rw [hrow i]))
      rw [hwi]
      refine ⟨?_, hspec.2⟩
      rw [bdOf_length]
      have h3 := getElem_length_le_foldr ws i h2
      rw [hwi] at h3
      have h4 : (ws.foldr pr []).length ≤ (T ++ ws.foldr pr []).length := by simp
      rcases le_total (2 ^ (n ^ k)) (T ++ ws.foldr pr []).length with h6 | h6
      · rw [min_eq_left h6]; exact h5
      · rw [min_eq_right h6]; omega
    refine ⟨by rw [List.length_append, hTlen]; omega, hrun, ?_⟩
    rw [isZeroS_iff, run2_val]
    have hU : (Finset.univ.filter fun y : Fin n → Bool => T.getD (tableIndex y) false = true) = S := by
      ext y
      have hi : tableIndex y < T.length := by rw [hTlen]; exact tableIndex_lt y
      rw [Finset.mem_filter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hS]
      simp [T, incS_iter_tableIndex]
    have hcnt := card_rows n T hTlen
    rw [hU] at hcnt
    omega

/-- **The statement of card ec9782f7518a.** -/
theorem census_card :
    ∀ L : Language Bool, L ∈ PEqualNP.Library.NEXP →
    ∃ (R : Set (List Bool × List Bool)) (a : ℕ),
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R ∧
    ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool),
          (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
          ∃ x : List Bool, x.length = n+1 ∧
          (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x,w) ∈ R) ∧
          ∀ w : List Bool, (x,w) ∈ R → 2 ^ n ≤ w.length ∧
            ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
              ∀ y, PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U := by
  intro L hL
  obtain ⟨R0, k, ⟨f, hf, hcpt⟩, hchar⟩ := hL
  have hL' : ∀ x : List Bool, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ f (x, w) = true := by
    intro x
    rw [hchar]
    simp only [hf]
  refine ⟨Rc f k, k + 2, Rc_polyTime f k hcpt, ?_⟩
  intro n hn S hS
  obtain ⟨x, hx, hv, w, hw, hR⟩ := census_complete f k L hL' n hn S hS
  exact ⟨x, hx, ⟨w, hw, hR⟩, fun w' hR' => census_sound f k L hL' n S hS x w' hx hv hR'⟩

end SP271

#print axioms SP271.census_sound
#print axioms SP271.census_complete
#print axioms SP271.census_card

-- End of machine-kit/SP271/CensusCard.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_bad7d08b
