import SP300.Count

/-!
# Card 6be784f8be1c: the vote test with a free ratio, part 3 (the theorem)

For every `k ≥ 11` and every field `K` with `2^k` elements there is a ratio `lam ≠ 0` such that the plain vote
test with `h = 1`, `d = lam` is invariant under both translations, accepts at most a third of all pairs, and
accepts more than half of the points of every line `v = (a^2 + a) x`. The only input is the general
character-sum bound of hub statement d98ada269fa2.
-/

namespace SP300

open SP282

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

theorem main {k : ℕ} (hK : Fintype.card K = 2 ^ k) (hk : 11 ≤ k) (hW : WeilAt K k) :
    ∃ lam : K, lam ≠ 0 ∧
      (∀ S : Finset (K × K), (∀ z, z ∈ S → test k lam z.1 z.2) → 3 * S.card ≤ Fintype.card K ^ 2) ∧
      ∀ (a : K) (L : Finset K), (∀ x, test k lam x ((a ^ 2 + a) * x) → x ∈ L) →
        Fintype.card K < 2 * L.card := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 2 ^ ((k + 1) / 2) := ⟨_, rfl⟩
  have hqw : Fintype.card K ≤ w * w := by
    rw [hK, hw, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwq : w * w ≤ 2 * Fintype.card K := by
    rw [hK, hw, ← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw64 : 64 ≤ w := by
    have : 2 ^ 6 ≤ 2 ^ ((k + 1) / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hw]; omega
  have h32 : 32 * w ≤ Fintype.card K := by
    have := Nat.mul_le_mul_right w hw64
    omega
  obtain ⟨lam, hl, hκ⟩ := exists_lam hK (by omega) hW w hqw (by omega)
  obtain ⟨c01, c10, c00⟩ := counts hK (by omega) lam hl
  have hB : |kap k lam| ≤ 2 * (w : ℤ) + 1 := two_poles k hW lam lam hl hl w hqw
  have hBl := (abs_le.mp hB).1
  have hq0 : (0 : ℤ) ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg _
  have h32z : 32 * (w : ℤ) ≤ (Fintype.card K : ℤ) := by exact_mod_cast h32
  refine ⟨lam, hl, ?_, ?_⟩
  · intro S hS
    have d := dens_le hK (by omega) lam S hS
    have dz : 4 * (S.card : ℤ) ≤ (Fintype.card K : ℤ) *
        ((D00 k lam).card + 2 * (D01 k lam).card + 2 * (D10 k lam).card) := by exact_mod_cast d
    have t1 : (Fintype.card K : ℤ) * (4 * ((D01 k lam).card : ℤ)) =
        (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 2 - kap k lam) := by rw [c01]
    have t2 : (Fintype.card K : ℤ) * (4 * ((D10 k lam).card : ℤ)) =
        (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 2 - kap k lam) := by rw [c10]
    have t0 : (Fintype.card K : ℤ) * (4 * ((D00 k lam).card : ℤ)) ≤
        (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) - 2 + kap k lam) := mul_le_mul_of_nonneg_left c00 hq0
    have t3 : 0 ≤ (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) + 30 + 9 * kap k lam) :=
      mul_nonneg hq0 (by linarith)
    have goal : 3 * (S.card : ℤ) ≤ (Fintype.card K : ℤ) ^ 2 := by nlinarith [dz, t1, t2, t0, t3]
    exact_mod_cast goal
  · intro a L hL
    have l := line_ge hK (by omega) lam hl (a ^ 2 + a) (trK_art hK a) L hL
    have lz : (Fintype.card K : ℤ) + 4 * ((D01 k lam).card : ℤ) ≤ 4 * (L.card : ℤ) + 8 := by exact_mod_cast l
    have goal : (Fintype.card K : ℤ) < 2 * (L.card : ℤ) := by linarith
    exact_mod_cast goal

end SP300

open SP300 SP282 in
/-- **The vote test for every `k ≥ 11`, from the general character-sum bound.** -/
theorem SP300.vote_of_weil (hWeil : open Finset Classical Polynomial in
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k →
  let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  ∀ A B : K[X], B.Separable → IsCoprime A B → A.natDegree < B.natDegree →
    |((∑ x ∈ univ.filter (fun x : K => B.eval x ≠ 0), (if tr (A.eval x / B.eval x) = 0 then (1 : ℤ) else -1) : ℤ) : ℝ)| ≤ (2 * (B.natDegree : ℝ) - 2) * Real.sqrt (q : ℝ) + 1) :
    open Finset Classical in
∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (k : ℕ),
  Fintype.card K = 2^k → 11 ≤ k →
  ∃ lam : K, lam ≠ 0 ∧
  (let q := Fintype.card K
  let tr := fun x : K => ∑ i ∈ range k, x^((2 : ℕ)^i)
  let h : K := 1
  let d : K := lam
  let vote := fun (s v : K) => if tr (v/s) = 0 then (1 : ℕ) else 0
  let test := fun (x v : K) => x ≠ 0 ∧ x ≠ h ∧
    3 ≤ vote x v + vote x (v+d) + vote (x+h) v + vote (x+h) (v+d)
  (∀ x v, (test (x+h) v ↔ test x v) ∧ (test x (v+d) ↔ test x v)) ∧
  3 * (univ.filter fun z : K × K => test z.1 z.2).card ≤ q^2 ∧
  ∀ a : K, q < 2 * (univ.filter fun x : K => test x ((a^2+a)*x)).card) := by
  intro K _ _ _ _ k hK hk
  have hW : WeilAt K k := hWeil K k hK
  obtain ⟨lam, hl, hd, hline⟩ := main hK hk hW
  refine ⟨lam, hl, ?_⟩
  intro q tr h d vote' test'
  refine ⟨fun x v => ⟨test_shift_x k lam x v, test_shift_v k lam x v⟩, ?_, ?_⟩
  · exact hd _ (fun z hz => (Finset.mem_filter.mp hz).2)
  · intro a
    exact hline a _ (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

#print axioms SP300.vote_of_weil
