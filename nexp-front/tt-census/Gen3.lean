import SP307.Gen2

/-!
# The query language `Bq` is in NEXP
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-- The honest witness `pr u (pr v pad)` is short enough. -/
theorem wit_bound (mp k d : ℕ) : ∃ K : ℕ, ∀ N L v : ℕ, L ≤ N + mp * (2 ^ (N ^ k) + k) → v ≤ (L + 2) ^ d →
    2 * N + 1 + (2 * v + 1 + (2 ^ (N ^ k) + k)) ≤ 2 ^ (K * (N ^ k + N + 1)) := by
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, c0 = mp + mp * k + 3 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = (c0 + 1) * d := ⟨_, rfl⟩
  refine ⟨A + k + 5, fun N L v hL hv => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = N ^ k + N + 1 := ⟨_, rfl⟩
  rw [← hE]
  have hE1 : 1 ≤ E := by omega
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ E := ⟨_, rfl⟩
  have pw : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hNP : N ≤ P := by
    rw [hP]; exact (Nat.lt_two_pow_self).le.trans (pw (by omega))
  have hJP : 2 ^ (N ^ k) ≤ P := by rw [hP]; exact pw (by omega)
  have hP1 : 1 ≤ P := by rw [hP]; exact Nat.one_le_two_pow
  -- L + 2 ≤ c0 * P
  have hL2 : L + 2 ≤ c0 * P := by
    have a1 : mp * 2 ^ (N ^ k) ≤ mp * P := Nat.mul_le_mul_left _ hJP
    have a2 : mp * k ≤ mp * k * P := Nat.le_mul_of_pos_right _ hP1
    have e : c0 * P = mp * P + mp * k * P + 3 * P := by rw [hc0]; ring
    rw [Nat.mul_add] at hL
    omega
  have hc0' : c0 ≤ 2 ^ c0 := (Nat.lt_two_pow_self).le
  have hv2 : v ≤ 2 ^ (A * E) := by
    refine hv.trans ?_
    calc (L + 2) ^ d ≤ (2 ^ c0 * 2 ^ E) ^ d :=
          Nat.pow_le_pow_left (hL2.trans (by rw [hP]; exact Nat.mul_le_mul_right _ hc0')) d
      _ = 2 ^ ((c0 + E) * d) := by rw [← pow_add, ← pow_mul]
      _ ≤ 2 ^ (A * E) := by
          refine pw ?_
          have h1 : c0 + E ≤ (c0 + 1) * E := by
            have : c0 ≤ c0 * E := Nat.le_mul_of_pos_right _ hE1
            rw [Nat.add_mul]; omega
          calc (c0 + E) * d ≤ (c0 + 1) * E * d := Nat.mul_le_mul_right d h1
            _ = A * E := by rw [hA]; ring
  have e2 : (A + k + 3) * E = A * E + k * E + 3 * E := by ring
  have e3 : (A + k + 5) * E = A * E + k * E + 5 * E := by ring
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ ((A + k + 3) * E) := ⟨_, rfl⟩
  have t1 : 2 * N + 2 ≤ M := by
    have h1 : 2 * N + 2 ≤ 4 * P := by omega
    have h2 : 4 * P = 2 ^ (E + 2) := by rw [hP, pow_add]; ring
    rw [hM]
    exact h1.trans (h2 ▸ pw (by rw [e2]; omega))
  have t2 : 2 * v ≤ M := by
    have h1 : 2 * v ≤ 2 ^ (A * E + 1) := by rw [pow_succ]; omega
    rw [hM]
    exact h1.trans (pw (by rw [e2]; omega))
  have t3 : 2 ^ (N ^ k) + k ≤ M := by
    have h1 : k ≤ 2 ^ (k * E) := (Nat.lt_two_pow_self).le.trans (pw (Nat.le_mul_of_pos_right _ hE1))
    have h2 : P ≤ 2 ^ (k * E + E) := by rw [hP]; exact pw (by omega)
    have h3 : 2 ^ (k * E) ≤ 2 ^ (k * E + E) := pw (by omega)
    have h4 : 2 ^ (k * E + E) + 2 ^ (k * E + E) = 2 ^ (k * E + E + 1) := by rw [pow_succ]; ring
    have h5 : 2 ^ (k * E + E + 1) ≤ M := by rw [hM]; exact pw (by rw [e2]; omega)
    omega
  have t4 : 4 * M = 2 ^ ((A + k + 3) * E + 2) := by rw [hM, pow_add]; ring
  have t5 : 2 ^ ((A + k + 3) * E + 2) ≤ 2 ^ ((A + k + 5) * E) := pw (by rw [e2, e3]; omega)
  omega

/-- **The query language is in NEXP.** -/
theorem Bq_NEXP {A : Language Bool} (hA : A ∈ NP) (k : ℕ) (q : List Bool × List Bool → List Bool)
    (hq : ComputableInTime encodePair (fun x : List Bool => x) q (fun m => 2 ^ (m ^ k) + k)) :
    Bq A k q ∈ NEXP := by
  obtain ⟨RA, pA, ⟨fA, hfA, hcA⟩, hAm⟩ := hA
  have hPT := PT_dB k q hq fA pA hcA
  obtain ⟨c2, hc2⟩ := hq
  obtain ⟨d, hd⟩ := poly_le_pow pA
  obtain ⟨K, hK⟩ := wit_bound (maxPush c2.tm) k d
  obtain ⟨a, ha⟩ := exp_fit K k
  refine ⟨{p | dB k q fA pA (pr p.1 p.2) = true}, a, dec_of_PT _ hPT, fun y => ?_⟩
  constructor
  · rintro ⟨x, j, rfl, hj, hmem⟩
    obtain ⟨v, hv, hRv⟩ := (hAm _).mp hmem
    obtain ⟨u, hu⟩ : ∃ u : List Bool, u = List.replicate x.length true := ⟨_, rfl⟩
    obtain ⟨pad, hpad⟩ : ∃ pad : List Bool, pad = List.replicate (2 ^ ((j ++ x).length ^ k) + k) true :=
      ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : List Bool, s = pr (j ++ x) (pr u (pr v pad)) := ⟨_, rfl⟩
    have eY : vY s = j ++ x := by rw [hs]; simp [vY]
    have eU : vU s = u := by rw [hs]; simp [vU]
    have eV : vV s = v := by rw [hs]; simp [vV]
    have eP : vP s = pad := by rw [hs]; simp [vP]
    have eJu : (vJu k s).length = j.length := by simp [vJu, eU, hu, hj]
    have hok : okS k s = true := by
      unfold okS chk1
      rw [Bool.and_eq_true, geq_iff, Bool.and_eq_true]
      simp only [decide_eq_true_eq, List.length_append, eJu, eY, eU, eP, hu, hpad, vC,
        List.length_replicate]
      omega
    have eX : gx k s = x := by
      simp only [gx, hok, if_true, vX, eY, eJu]
      exact List.drop_left' rfl
    have eJ : gj k s = j := by
      simp only [gj, hok, if_true, vJ, eY, eJu]
      exact List.take_left' rfl
    have eQ : vQ k q s = q (x, j) := by simp only [vQ, eX, eJ]
    refine ⟨pr u (pr v pad), ?_, ?_⟩
    · -- the length of the witness
      have hL : (q (x, j)).length ≤ (j ++ x).length +
          maxPush c2.tm * (2 ^ ((j ++ x).length ^ k) + k) := by
        have h1 := out_length c2 (x, j)
        rw [enc_length] at h1
        have h2 := hc2 (x.length + j.length)
        have h3 : maxPush c2.tm * c2.time (x.length + j.length) ≤
            maxPush c2.tm * (2 ^ ((x.length + j.length) ^ k) + k) := Nat.mul_le_mul_left _ h2
        have h4 : (j ++ x).length = x.length + j.length := by simp; omega
        rw [h4]
        exact h1.trans (Nat.add_le_add_left h3 _)
      have hv' : v.length ≤ ((q (x, j)).length + 2) ^ d := hv.trans (hd _)
      have hb := hK (j ++ x).length (q (x, j)).length v.length hL hv'
      have hux : u.length ≤ (j ++ x).length := by simp [hu]
      rw [pr_length, pr_length, hpad, List.length_replicate]
      refine le_trans ?_ ((hb.trans (ha _)))
      omega
    · show dB k q fA pA (pr (j ++ x) (pr u (pr v pad))) = true
      rw [← hs]
      unfold dB
      rw [Bool.and_eq_true, Bool.and_eq_true, eQ, eV]
      exact ⟨hok, (hfA _).mp hRv, by simpa using hv⟩
  · rintro ⟨w, -, hw⟩
    have hdB : dB k q fA pA (pr y w) = true := hw
    unfold dB at hdB
    rw [Bool.and_eq_true, Bool.and_eq_true] at hdB
    obtain ⟨hok, hf, hlen⟩ := hdB
    obtain ⟨f1, f2, f3, f4, f5⟩ := ok_facts k _ hok
    refine ⟨vX k (pr y w), vJ k (pr y w), ?_, by rw [f3, f2], ?_⟩
    · rw [f4]; simp [vY]
    · have hQ : vQ k q (pr y w) = q (vX k (pr y w), vJ k (pr y w)) := by simp [vQ, gx, gj, hok]
      rw [← hQ]
      exact (hAm _).mpr ⟨vV (pr y w), by simpa using hlen, (hfA _).mpr hf⟩

end SP307

#print axioms SP307.Bq_NEXP
