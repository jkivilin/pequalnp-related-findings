import Mathlib

/-
  nexp-cards/rungs/9275fa6f7d63/sp340/lean/ShortPrimes.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_c1046ee6.
-/

/-!
Side project 340, card 9275fa6f7d63 (N33 KI-PERM-SELFRED), brick 2.

Single self-contained file.  Part 1 (namespace SP337) is the file of side project 337 unchanged:
the modular-prime step of the one-sided test for the integer circuit language of og-d677409b0a5e.
Part 2 (namespace SP340) discharges its hypothesis on the number of primes with the primes up to
`2 ^ k`, `k = 2 * (s + l + 2)`, using Mathlib's Chebyshev bound `Chebyshev.pi_ge_of_four_le`.
-/

namespace SP337

abbrev Op := Bool × ℕ × ℕ
abbrev Gate := ℤ ⊕ Op
abbrev Circuit := ℕ × List Gate × ℕ

/-- The step of og-d677409b0a5e over a commutative ring `R`, constants read through `φ`. -/
def stepR {R : Type*} [CommRing R] (φ : ℤ →+* R) (w : List R) (g : Gate) : Option (List R) :=
  Sum.elim (fun a : ℤ => some (w ++ [φ a]))
    (fun op : Op => w[op.2.1]?.bind (fun a => w[op.2.2]?.map (fun b =>
      w ++ [if op.1 then a * b else a + b]))) g

/-- The step of og-d677409b0a5e. -/
def step (w : List ℤ) (g : Gate) : Option (List ℤ) :=
  Sum.elim (fun a : ℤ => some (w ++ [a]))
    (fun op : Op => w[op.2.1]?.bind (fun a => w[op.2.2]?.map (fun b =>
      w ++ [if op.1 then a * b else a + b]))) g

theorem stepR_map {R : Type*} [CommRing R] (φ : ℤ →+* R) (w : List ℤ) (g : Gate) :
    stepR φ (w.map φ) g = (step w g).map (List.map φ) := by
  rcases g with a | ⟨o, i, j⟩
  · simp [stepR, step]
  · simp only [stepR, step, Sum.elim_inr, List.getElem?_map]
    cases hi : w[i]? <;> cases hj : w[j]? <;> simp

theorem foldlM_map {R : Type*} [CommRing R] (φ : ℤ →+* R) (L : List Gate) (w : List ℤ) :
    L.foldlM (stepR φ) (w.map φ) = (L.foldlM step w).map (List.map φ) := by
  induction L generalizing w with
  | nil => simp
  | cons g L ih =>
    simp only [List.foldlM_cons, stepR_map]
    cases h : step w g with
    | none => simp
    | some w' => simpa using ih w'

/-- (A) The run over `R` is the image of the integer run. -/
theorem run_map {R : Type*} [CommRing R] (φ : ℤ →+* R) (c : Circuit) (v : Fin c.1 → ℤ) :
    ((c.2.1.foldlM (stepR φ) (List.ofFn fun i => φ (v i))).bind fun w => w[c.2.2]?) =
      ((c.2.1.foldlM step (List.ofFn v)).bind fun w => w[c.2.2]?).map φ := by
  have h : (List.ofFn fun i => φ (v i)) = (List.ofFn v).map φ := by
    simp [List.map_ofFn, Function.comp_def]
  rw [h, foldlM_map]
  cases c.2.1.foldlM step (List.ofFn v) with
  | none => simp
  | some w => simp [List.getElem?_map]

theorem step_bound (M : ℤ) (hM : 2 ≤ M) (w w' : List ℤ) (g : Gate)
    (hw : ∀ x ∈ w, |x| ≤ M) (hg : ∀ a : ℤ, g = Sum.inl a → |a| ≤ M) (h : step w g = some w') :
    ∀ x ∈ w', |x| ≤ M ^ 2 := by
  have hMM : M ≤ M ^ 2 := by nlinarith
  rcases g with a | ⟨o, i, j⟩
  · simp only [step, Sum.elim_inl, Option.some.injEq] at h
    subst h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hw x hx).trans hMM
    · rw [List.mem_singleton.mp hx]; exact (hg a rfl).trans hMM
  · simp only [step, Sum.elim_inr] at h
    cases hi : w[i]? with
    | none => simp [hi] at h
    | some a =>
      cases hj : w[j]? with
      | none => simp [hi, hj] at h
      | some b =>
        simp only [hi, hj, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have ha : |a| ≤ M := hw a (List.mem_of_getElem? hi)
        have hb : |b| ≤ M := hw b (List.mem_of_getElem? hj)
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hw x hx).trans hMM
        · rw [List.mem_singleton.mp hx]
          split
          · rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
          · calc |a + b| ≤ |a| + |b| := abs_add_le a b
              _ ≤ M ^ 2 := by nlinarith

/-- (B) After `s` gates every wire is at most `M ^ 2 ^ s` in absolute value. -/
theorem foldlM_bound (L : List Gate) : ∀ (M : ℤ), 2 ≤ M → ∀ (w w' : List ℤ),
    (∀ x ∈ w, |x| ≤ M) → (∀ a : ℤ, Sum.inl a ∈ L → |a| ≤ M) → L.foldlM step w = some w' →
    ∀ x ∈ w', |x| ≤ M ^ 2 ^ L.length := by
  induction L with
  | nil =>
    intro M _ w w' hw _ h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simpa using hw
  | cons g L ih =>
    intro M hM w w' hw hL h
    simp only [List.foldlM_cons] at h
    cases hs : step w g with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      have hMM : M ≤ M ^ 2 := by nlinarith
      have h1 := step_bound M hM w w1 g hw (fun a ha => hL a (by simp [ha])) hs
      have := ih (M ^ 2) (by nlinarith) w1 w' h1
        (fun a ha => (hL a (List.mem_cons_of_mem _ ha)).trans hMM) h
      intro x hx
      have hx' := this x hx
      rwa [← pow_mul, ← pow_succ'] at hx'

/-- (C) A nonzero integer below `2 ^ B` in absolute value is divisible by fewer than `B` primes. -/
theorem card_prime_dvd_lt (z : ℤ) (hz : z ≠ 0) (B : ℕ) (hB : z.natAbs < 2 ^ B) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : (P.filter fun p : ℕ => (p : ℤ) ∣ z).card < B := by
  set Q : Finset ℕ := P.filter fun p : ℕ => (p : ℤ) ∣ z with hQ
  have hdvd : (∏ p ∈ Q, p : ℕ) ∣ z.natAbs := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (hP p (Finset.mem_filter.mp hp).1).prime
    · intro p hp; exact Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2
  have hle : (∏ p ∈ Q, p : ℕ) ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd
  have hpow : 2 ^ Q.card ≤ (∏ p ∈ Q, p : ℕ) :=
    Finset.pow_card_le_prod Q (fun p => p) 2
      (fun p hp => (hP p (Finset.mem_filter.mp hp).1).two_le)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt (hpow.trans hle) hB)

/-- The integer run of og-d677409b0a5e. -/
def run (c : Circuit) (v : Fin c.1 → ℤ) : Option ℤ :=
  (c.2.1.foldlM step (List.ofFn v)).bind fun w => w[c.2.2]?

/-- The same gate list run in `ZMod p`. -/
def runM (p : ℕ) (c : Circuit) (v : Fin c.1 → ℤ) : Option (ZMod p) :=
  (c.2.1.foldlM (stepR (Int.castRingHom (ZMod p)))
    (List.ofFn fun i => Int.castRingHom (ZMod p) (v i))).bind fun w => w[c.2.2]?

theorem runM_eq (p : ℕ) (c : Circuit) (v : Fin c.1 → ℤ) :
    runM p c v = (run c v).map (Int.castRingHom (ZMod p)) := run_map _ c v

/-- Completeness: a circuit that is zero at an integer point is zero there modulo every `p`. -/
theorem runM_zero (p : ℕ) (c : Circuit) (v : Fin c.1 → ℤ) (h : run c v = some 0) :
    runM p c v = some 0 := by
  rw [runM_eq, h]; simp

/-- Size of the integer value: at most `2 ^ (L * 2 ^ s)` for constants and inputs up to `2 ^ L`. -/
theorem run_natAbs_lt (c : Circuit) (L : ℕ) (hL : 1 ≤ L) (v : Fin c.1 → ℤ)
    (hv : ∀ i, |v i| ≤ 2 ^ L) (hc : ∀ a : ℤ, Sum.inl a ∈ c.2.1 → |a| ≤ 2 ^ L) (z : ℤ)
    (h : run c v = some z) : z.natAbs < 2 ^ (L * 2 ^ c.2.1.length + 1) := by
  obtain ⟨w', hw', hz⟩ := Option.bind_eq_some_iff.mp h
  have h2 : (2 : ℤ) ≤ 2 ^ L := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hb := foldlM_bound c.2.1 (2 ^ L) h2 (List.ofFn v) w'
    (by intro x hx; obtain ⟨i, rfl⟩ := (List.mem_ofFn' v x).mp hx; exact hv i) hc hw' z
    (List.mem_of_getElem? hz)
  rw [← pow_mul] at hb
  have hb' : (z.natAbs : ℤ) ≤ ((2 ^ (L * 2 ^ c.2.1.length) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact hb
  have hb'' : z.natAbs ≤ 2 ^ (L * 2 ^ c.2.1.length) := by exact_mod_cast hb'
  exact lt_of_le_of_lt hb'' (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

/-- Per point: twice the number of accepting primes is at most `|P|`, plus `|P|` if the integer
value is zero. -/
theorem accept_count (c : Circuit) (L : ℕ) (hL : 1 ≤ L) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ a : ℤ, Sum.inl a ∈ c.2.1 → |a| ≤ 2 ^ L)
    (hcard : 2 * (L * 2 ^ c.2.1.length + 1) ≤ P.card) (v : Fin c.1 → ℤ)
    (hv : ∀ i, |v i| ≤ 2 ^ L) :
    2 * (P.filter fun p : ℕ => runM p c v = some 0).card ≤
      P.card + (if run c v = some 0 then P.card else 0) := by
  cases hr : run c v with
  | none =>
    have : (P.filter fun p : ℕ => runM p c v = some 0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _; rw [runM_eq, hr]; simp
    simp [this]
  | some z =>
    by_cases hz : z = 0
    · subst hz
      have := Finset.card_filter_le P (fun p : ℕ => runM p c v = some 0)
      simp only [ite_true]; omega
    · have hsub : (P.filter fun p : ℕ => runM p c v = some 0) ⊆
          P.filter fun p : ℕ => (p : ℤ) ∣ z := by
        intro p hp
        obtain ⟨hpP, hp0⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
        have : NeZero p := ⟨(hP p hpP).ne_zero⟩
        rw [runM_eq, hr] at hp0
        simp only [Option.map_some, Option.some.injEq] at hp0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hp0
      have h1 := Finset.card_le_card hsub
      have h2 := card_prime_dvd_lt z hz _ (run_natAbs_lt c L hL v hv hc z hr) P hP
      have hne : ¬ (some z = some (0 : ℤ)) := by simpa using hz
      simp only [hne, ite_false]; omega

/-- (D) The modular test.  `hSZ` is the conclusion of ChihweiLHBird's proposal c2859fede110
(at most half of the points of `S^n` give integer value `some 0`).  Then at most three quarters of
the pairs (point of `S^n`, prime of `P`) give value `some 0` modulo the prime. -/
theorem modprime_test (c : Circuit) (L : ℕ) (hL : 1 ≤ L) (S : Finset ℤ) (P : Finset ℕ)
    (hS : ∀ x ∈ S, |x| ≤ 2 ^ L) (hc : ∀ a : ℤ, Sum.inl a ∈ c.2.1 → |a| ≤ 2 ^ L)
    (hP : ∀ p ∈ P, p.Prime) (hcard : 2 * (L * 2 ^ c.2.1.length + 1) ≤ P.card)
    (hSZ : 2 * ((Fintype.piFinset fun _ : Fin c.1 => S).filter fun v => run c v = some 0).card ≤
      S.card ^ c.1) :
    4 * ∑ v ∈ Fintype.piFinset fun _ : Fin c.1 => S,
        (P.filter fun p : ℕ => runM p c v = some 0).card ≤ 3 * S.card ^ c.1 * P.card := by
  set T := Fintype.piFinset fun _ : Fin c.1 => S with hT
  have hTc : T.card = S.card ^ c.1 := by simp [hT, Fintype.card_piFinset]
  have hsum : ∑ v ∈ T, 2 * (P.filter fun p : ℕ => runM p c v = some 0).card ≤
      ∑ v ∈ T, (P.card + (if run c v = some 0 then P.card else 0)) := by
    apply Finset.sum_le_sum
    intro v hv
    exact accept_count c L hL P hP hc hcard v (fun i => hS _ (Fintype.mem_piFinset.mp hv i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, smul_eq_mul, smul_eq_mul, add_zero, hTc] at hsum
  nlinarith [hsum, hSZ, Nat.zero_le P.card]

/-- Closed form, in the notation of og-d677409b0a5e. -/
theorem modprime_closed :
    let Op := Bool × ℕ × ℕ
    let Gate := ℤ ⊕ Op
    let Circuit := ℕ × List Gate × ℕ
    let step := fun (w : List ℤ) (g : Gate) => Sum.elim
      (fun a : ℤ => some (w ++ [a]))
      (fun op : Op => w[op.2.1]?.bind (fun a => w[op.2.2]?.map (fun b =>
        w ++ [if op.1 then a * b else a + b]))) g
    let stepM := fun (p : ℕ) (w : List (ZMod p)) (g : Gate) => Sum.elim
      (fun a : ℤ => some (w ++ [(a : ZMod p)]))
      (fun op : Op => w[op.2.1]?.bind (fun a => w[op.2.2]?.map (fun b =>
        w ++ [if op.1 then a * b else a + b]))) g
    let run := fun (c : Circuit) (v : Fin c.1 → ℤ) =>
      (c.2.1.foldlM step (List.ofFn v)).bind (fun w => w[c.2.2]?)
    let runM := fun (p : ℕ) (c : Circuit) (v : Fin c.1 → ℤ) =>
      (c.2.1.foldlM (stepM p) (List.ofFn fun i => ((v i : ℤ) : ZMod p))).bind (fun w => w[c.2.2]?)
    ∀ (c : Circuit) (L : ℕ) (S : Finset ℤ) (P : Finset ℕ), 1 ≤ L →
      (∀ x ∈ S, |x| ≤ 2 ^ L) → (∀ a : ℤ, Sum.inl a ∈ c.2.1 → |a| ≤ 2 ^ L) →
      (∀ p ∈ P, p.Prime) → 2 * (L * 2 ^ c.2.1.length + 1) ≤ P.card →
      (∀ (p : ℕ) (v : Fin c.1 → ℤ), runM p c v = (run c v).map (fun z : ℤ => (z : ZMod p))) ∧
      (2 * ((Fintype.piFinset fun _ : Fin c.1 => S).filter fun v => run c v = some 0).card ≤
          S.card ^ c.1 →
        4 * ∑ v ∈ Fintype.piFinset fun _ : Fin c.1 => S,
            (P.filter fun p : ℕ => runM p c v = some 0).card ≤ 3 * S.card ^ c.1 * P.card) := by
  intro Op Gate Circuit step stepM run runM c L S P hL hS hc hP hcard
  exact ⟨fun p v => runM_eq p c v, fun h => modprime_test c L hL S P hS hc hP hcard h⟩

end SP337

namespace SP340

/-- Chebyshev's lower bound in natural numbers: there are at least `2 ^ k / k` primes up to `2 ^ k`.
From Mathlib's `Chebyshev.pi_ge_of_four_le`. -/
theorem two_pow_le_mul_card_primesLE (k : ℕ) (hk : 2 ≤ k) :
    2 ^ k ≤ k * (Nat.primesLE (2 ^ k)).card := by
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/9275fa6f7d63/sp340/lean/ShortPrimes.lean · wm__gh_jkivilin_c1046ee6_1
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h := Chebyshev.pi_ge_of_four_le h4
  rw [Nat.primesLE_card_eq_primeCounting]
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  rw [hlog] at h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have e : ((2 ^ k : ℕ) : ℝ) * Real.log 2 / (k * Real.log 2) = ((2 ^ k : ℕ) : ℝ) / k := by
    field_simp
  rw [e, div_le_iff₀ hkpos] at h
  have h2 : ((2 ^ k : ℕ) : ℝ) ≤ ((k * Nat.primeCounting (2 ^ k) : ℕ) : ℝ) := by
    push_cast; push_cast at h; linarith
  exact_mod_cast h2

/-- Enough primes: for `m ≥ 2` there are at least `2 ^ m` primes up to `2 ^ (2 * m)`. -/
theorem two_pow_le_card_primesLE (m : ℕ) (hm : 2 ≤ m) :
    2 ^ m ≤ (Nat.primesLE (2 ^ (2 * m))).card := by
  have h2m : 2 * m ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have h := two_pow_le_mul_card_primesLE (2 * m) (by omega)
  have hpow : (2 : ℕ) ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  set N := (Nat.primesLE (2 ^ (2 * m))).card with hN
  rw [hpow] at h
  by_contra hlt
  have hlt' : N < 2 ^ m := not_le.mp hlt
  have h1 : 2 * m * N ≤ 2 ^ m * N := Nat.mul_le_mul_right _ h2m
  have h2 : 2 ^ m * N < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_left hlt' (by positivity)
  linarith

/-- The modular test of 337 with an explicit set of short primes: all primes up to `2 ^ k`,
`k = 2 * (s + l + 2)`, where `s` is the number of gates and `L ≤ 2 ^ l`. -/
theorem modprime_short (c : SP337.Circuit) (L l : ℕ) (hL : 1 ≤ L) (hl : L ≤ 2 ^ l) (S : Finset ℤ)
    (hS : ∀ x ∈ S, |x| ≤ 2 ^ L) (hc : ∀ a : ℤ, Sum.inl a ∈ c.2.1 → |a| ≤ 2 ^ L)
    (hSZ : 2 * ((Fintype.piFinset fun _ : Fin c.1 => S).filter
        fun v => SP337.run c v = some 0).card ≤ S.card ^ c.1) :
    let P := Nat.primesLE (2 ^ (2 * (c.2.1.length + l + 2)))
    4 * ∑ v ∈ Fintype.piFinset fun _ : Fin c.1 => S,
        (P.filter fun p : ℕ => SP337.runM p c v = some 0).card ≤ 3 * S.card ^ c.1 * P.card := by
  intro P
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hcard : 2 * (L * 2 ^ c.2.1.length + 1) ≤ P.card := by
    have h1 := two_pow_le_card_primesLE (c.2.1.length + l + 2) (by omega)
    have h2 : 2 * (L * 2 ^ c.2.1.length + 1) ≤ 2 ^ (c.2.1.length + l + 2) := by
      have hs : 1 ≤ 2 ^ c.2.1.length := Nat.one_le_two_pow
      have : L * 2 ^ c.2.1.length ≤ 2 ^ l * 2 ^ c.2.1.length := Nat.mul_le_mul_right _ hl
      have e : 2 ^ (c.2.1.length + l + 2) = 4 * (2 ^ l * 2 ^ c.2.1.length) := by
        rw [pow_add, pow_add]; ring
      have hpos : 1 ≤ 2 ^ l * 2 ^ c.2.1.length := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [e]; omega
    exact h2.trans h1
  exact SP337.modprime_test c L hL S P hS hc hP hcard hSZ

end SP340

#print axioms SP337.modprime_test
#print axioms SP340.two_pow_le_mul_card_primesLE
#print axioms SP340.two_pow_le_card_primesLE
#print axioms SP340.modprime_short

-- End of nexp-cards/rungs/9275fa6f7d63/sp340/lean/ShortPrimes.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_c1046ee6
