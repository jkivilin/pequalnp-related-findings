import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.CircuitLowerBounds

/-
  miller-grh/lean/Miller.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_24afba18.
-/

/-!
# Miller's primality test from Bach's bound

Proved here: if every proper subgroup of the units mod `n` misses some positive integer below
`2 (ln n)²` (Bach's bound, a theorem under GRH), then an odd `n > 1` is prime exactly when every
base below that bound passes the strong test. Stated, not proved: GRH for Dirichlet L-functions,
that GRH gives Bach's bound, and that PRIMES is in P.
-/

namespace SP53

/-- The exponent of 2 in `n - 1`. -/
def sOf (n : ℕ) : ℕ := (n - 1).factorization 2

/-- The odd part of `n - 1`. -/
def dOf (n : ℕ) : ℕ := (n - 1) / 2 ^ sOf n

theorem sd (n : ℕ) : 2 ^ sOf n * dOf n = n - 1 := Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2

theorem d_odd (n : ℕ) (hn : 1 < n) : Odd (dOf n) := by
  have h := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n - 1 ≠ 0)
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact h

theorem s_pos (n : ℕ) (hn : 1 < n) (hodd : Odd n) : 1 ≤ sOf n := by
  have h2 : 2 ∣ n - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2

/-- The strong test (Miller, Rabin) for the residue `x` mod `n`: with `n - 1 = 2^s d`, `d` odd,
`x^d = 1` or `x^(2^r d) = -1` for some `r < s`. -/
def SPPz (n : ℕ) (x : ZMod n) : Prop :=
  x ^ dOf n = 1 ∨ ∃ r < sOf n, x ^ (2 ^ r * dOf n) = -1

/-- The base `a` passes the strong test for `n`. -/
def SPP (n a : ℕ) : Prop := SPPz n (a : ZMod n)

theorem spp_pow (n : ℕ) (x : ZMod n) (h : SPPz n x) : x ^ (n - 1) = 1 := by
  rw [← sd n]
  rcases h with h | ⟨r, hr, h⟩
  · rw [mul_comm, pow_mul, h, one_pow]
  · have e : 2 ^ sOf n * dOf n = 2 ^ r * dOf n * 2 ^ (sOf n - r) := by
      have : sOf n = r + (sOf n - r) := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [e, pow_mul, h]
    exact Even.neg_one_pow ⟨2 ^ (sOf n - r - 1), by
      have : sOf n - r = (sOf n - r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring⟩

theorem spp_unit (n : ℕ) (hn : 1 < n) (x : ZMod n) (h : SPPz n x) : IsUnit x :=
  IsUnit.of_pow_eq_one (spp_pow n x h) (by omega)

theorem sqrt_chain {F : Type*} [Field F] (y : F) : ∀ s : ℕ, y ^ (2 ^ s) = 1 →
    y = 1 ∨ ∃ r < s, y ^ (2 ^ r) = -1 := by
  intro s
  induction s with
  | zero => intro h; left; simpa using h
  | succ s ih =>
    intro h
    have h2 : (y ^ (2 ^ s)) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact h
    have h3 : y ^ (2 ^ s) * y ^ (2 ^ s) = 1 := by rw [← sq]; exact h2
    rcases mul_self_eq_one_iff.mp h3 with h1 | h1
    · rcases ih h1 with h3 | ⟨r, hr, h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨r, by omega, h3⟩
    · exact Or.inr ⟨s, by omega, h1⟩

/-- A prime passes the strong test for every base it does not divide. -/
theorem prime_passes (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) : SPP p a := by
  have : Fact p.Prime := ⟨hp⟩
  have hx : (a : ZMod p) ≠ 0 := by
    intro h; exact ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  have h1 : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  rw [← sd p, mul_comm, pow_mul] at h1
  rcases sqrt_chain _ _ h1 with h | ⟨r, hr, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨r, hr, ?_⟩
    rw [mul_comm, pow_mul]; exact h

theorem neg_one_zpow_cases {G : Type*} [Group G] [HasDistribNeg G] (j : ℤ) :
    (-1 : G) ^ j = 1 ∨ (-1 : G) ^ j = -1 := by
  rcases Int.even_or_odd j with h | h
  · exact Or.inl (Even.neg_one_zpow h)
  · exact Or.inr (Odd.neg_one_zpow h)

/-- Two coprime factors, both above 2: the strong liars lie in a proper subgroup. -/
theorem coprime_case (a b : ℕ) (hab : a.Coprime b) (ha : 2 < a) (hb : 2 < b) (hodd : Odd (a * b)) :
    ∃ H : Subgroup (ZMod (a * b))ˣ, H ≠ ⊤ ∧ ∀ u : (ZMod (a * b))ˣ, SPPz (a * b) (u : ZMod (a * b)) → u ∈ H := by
  classical
  have hn : 1 < a * b := by nlinarith
  have hs := s_pos (a * b) hn hodd
  have hd := d_odd (a * b) hn
  set s := sOf (a * b) with hsdef
  set d := dOf (a * b) with hddef
  let P : ℕ → Prop := fun r => ∃ v : (ZMod (a * b))ˣ, (v : ZMod (a * b)) ^ (2 ^ r * d) = -1
  have P0 : P 0 := ⟨-1, by
    simp only [pow_zero, one_mul, Units.val_neg, Units.val_one]
    exact Odd.neg_one_pow hd⟩
  set k := Nat.findGreatest P (s - 1) with hk
  have Pk : P k := Nat.findGreatest_spec (Nat.zero_le _) P0
  have kmax : ∀ r, r ≤ s - 1 → P r → r ≤ k := fun r hr h => Nat.le_findGreatest hr h
  set mm := 2 ^ k * d with hmm
  refine ⟨(Subgroup.zpowers (-1 : (ZMod (a * b))ˣ)).comap (powMonoidHom mm), ?_, ?_⟩
  · intro htop
    obtain ⟨v, hv⟩ := Pk
    let e := ZMod.chineseRemainder hab
    set c : ZMod (a * b) := e.symm ((e (v : ZMod (a * b))).1, 1) with hc
    set c' : ZMod (a * b) := e.symm ((e ((v⁻¹ : (ZMod (a * b))ˣ) : ZMod (a * b))).1, 1) with hc'
    have hcc : c * c' = 1 := by
      rw [hc, hc', ← map_mul]
      have : ((e (v : ZMod (a * b))).1, (1 : ZMod b)) * ((e ((v⁻¹ : (ZMod (a * b))ˣ) : ZMod (a * b))).1, 1)
          = (1, 1) := by
        rw [Prod.mk_mul_mk, mul_one, ← Prod.fst_mul, ← map_mul]
        simp
      rw [this]
      exact map_one e.symm
    let uc : (ZMod (a * b))ˣ := Units.mkOfMulEqOne c c' hcc
    have hmem : uc ∈ (Subgroup.zpowers (-1 : (ZMod (a * b))ˣ)).comap (powMonoidHom mm) := by
      rw [htop]; exact Subgroup.mem_top _
    rw [Subgroup.mem_comap, Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    have ecm : e (c ^ mm) = (-1, 1) := by
      rw [map_pow, hc, RingEquiv.apply_symm_apply, Prod.pow_mk, one_pow, ← Prod.pow_fst, ← map_pow, hv]
      simp
    have hval : ((powMonoidHom mm uc : (ZMod (a * b))ˣ) : ZMod (a * b)) = c ^ mm := by
      simp [uc, powMonoidHom]
    have fa : Fact (2 < a) := ⟨ha⟩
    have fb : Fact (2 < b) := ⟨hb⟩
    rcases neg_one_zpow_cases (G := (ZMod (a * b))ˣ) j with h1 | h1
    · rw [h1] at hj
      have : c ^ mm = 1 := by rw [← hval, ← hj]; rfl
      rw [this, map_one] at ecm
      have := congrArg Prod.fst ecm
      exact ZMod.neg_one_ne_one this.symm
    · rw [h1] at hj
      have : c ^ mm = -1 := by rw [← hval, ← hj]; simp
      rw [this, map_neg, map_one] at ecm
      have := congrArg Prod.snd ecm
      simp only [Prod.snd_neg, Prod.snd_one] at this
      exact ZMod.neg_one_ne_one this
  · intro u hu
    rw [Subgroup.mem_comap]
    show u ^ mm ∈ Subgroup.zpowers (-1 : (ZMod (a * b))ˣ)
    rcases hu with h | ⟨r, hr, h⟩
    · have : u ^ mm = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, hmm, mul_comm (2 ^ k) d, pow_mul, h, one_pow]; rfl
      rw [this]; exact Subgroup.one_mem _
    · have hrk : r ≤ k := kmax r (by omega) ⟨u, h⟩
      have : u ^ mm = (-1 : (ZMod (a * b))ˣ) ^ (2 ^ (k - r)) := by
        apply Units.ext
        have e1 : mm = 2 ^ r * d * 2 ^ (k - r) := by
          have : k = r + (k - r) := by omega
          rw [hmm]
          conv_lhs => rw [this, pow_add]
          ring
        rw [Units.val_pow_eq_pow_val, e1, pow_mul, h]
        simp
      rw [this]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

/-- A square divides `n`: the strong liars lie in a proper subgroup. -/
theorem square_case (n p : ℕ) (hn : 1 < n) (hp : p.Prime) (hpp : p * p ∣ n) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧ ∀ u : (ZMod n)ˣ, SPPz n (u : ZMod n) → u ∈ H := by
  have : NeZero n := ⟨by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨(powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker, ?_, ?_⟩
  · intro htop
    have hcard : p ∣ Nat.card (ZMod n)ˣ := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      have h1 : Nat.totient (p ^ 2) ∣ Nat.totient n :=
        Nat.totient_dvd_of_dvd (by rw [pow_two]; exact hpp)
      rw [Nat.totient_prime_pow hp (by norm_num)] at h1
      have e : p ^ (2 - 1) * (p - 1) = p * (p - 1) := by norm_num
      rw [e] at h1
      exact dvd_trans (dvd_mul_right p _) h1
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hcard
    have hmem : g ∈ (powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker := by
      rw [htop]; exact Subgroup.mem_top _
    rw [MonoidHom.mem_ker] at hmem
    have h1 : g ^ (n - 1) = 1 := hmem
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg] at h2
    have h3 : p ∣ n := dvd_trans (Dvd.intro _ rfl) hpp
    have h4 : p ∣ n - (n - 1) := Nat.dvd_sub h3 h2
    have h5 : n - (n - 1) = 1 := by omega
    rw [h5] at h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  · intro u hu
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show ((u ^ (n - 1) : (ZMod n)ˣ) : ZMod n) = 1
    rw [Units.val_pow_eq_pow_val]
    exact spp_pow n _ hu

/-- For an odd composite `n`, the residues that pass the strong test lie in a proper subgroup of
the units. -/
theorem liars_proper (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hc : ¬ n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧ ∀ u : (ZMod n)ˣ, SPPz n (u : ZMod n) → u ∈ H := by
  by_cases hsq : Squarefree n
  · have hp := Nat.minFac_prime (by omega : n ≠ 1)
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm1 : 1 < m := by
      by_contra h
      have : m = 0 ∨ m = 1 := by omega
      rcases this with h0 | h1
      · rw [h0, mul_zero] at hm; omega
      · rw [h1, mul_one] at hm; rw [hm] at hc; exact hc hp
    have hcop : (n.minFac).Coprime m := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have : n.minFac * n.minFac ∣ n := by
        obtain ⟨t, ht⟩ := hd
        exact ⟨t, by
          calc n = n.minFac * m := hm
            _ = n.minFac * n.minFac * t := by rw [ht]; ring⟩
      have := hsq _ this
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
    have oddp : Odd n.minFac := by
      rcases Nat.even_or_odd n.minFac with he | ho
      · exfalso
        have h2 : 2 ∣ n := dvd_trans (even_iff_two_dvd.mp he) (Nat.minFac_dvd n)
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
      · exact ho
    have oddm : Odd m := by
      rcases Nat.even_or_odd m with he | ho
      · exfalso
        have h2 : 2 ∣ n := by rw [hm]; exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp he) _
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
      · exact ho
    have p3 : 2 < n.minFac := by
      have := hp.two_le
      obtain ⟨t, ht⟩ := oddp
      omega
    have m3 : 2 < m := by
      obtain ⟨t, ht⟩ := oddm
      omega
    have key := coprime_case n.minFac m hcop p3 m3 (by rw [← hm]; exact hodd)
    rw [← hm] at key
    exact key
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
-- github.com/jkivilin/pequalnp-related-findings · miller-grh/lean/Miller.lean · wm__gh_jkivilin_24afba18_1
    exact square_case n p hn hp hpp

/-- Bach's bound, as a statement: every proper subgroup of the units mod `n` misses the residue
of some positive integer below `2 (ln n)²` (and below `n`). Bach (1990) proves it under GRH. -/
def BachBound : Prop :=
  ∀ n : ℕ, 1 < n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 1 ≤ a ∧ a < n ∧ (a : ℝ) < 2 * (Real.log n) ^ 2 ∧
      ∀ u : (ZMod n)ˣ, (u : ZMod n) = (a : ZMod n) → u ∉ H

/-- Miller's test is correct, given Bach's bound: an odd `n > 1` is prime exactly when every
base `a` with `1 ≤ a < n` and `a < 2 (ln n)²` passes the strong test. -/
theorem miller_correct (hB : BachBound) (n : ℕ) (hn : 1 < n) (hodd : Odd n) :
    n.Prime ↔ ∀ a : ℕ, 1 ≤ a → a < n → (a : ℝ) < 2 * (Real.log n) ^ 2 → SPP n a := by
  constructor
  · intro hp a ha1 han _
    exact prime_passes n hp a (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  · intro h
    by_contra hc
    obtain ⟨H, hH, hl⟩ := liars_proper n hn hodd hc
    obtain ⟨a, ha1, han, hab, hout⟩ := hB n hn H hH
    have hs := h a ha1 han hab
    obtain ⟨u, hu⟩ := spp_unit n hn _ hs
    exact hout u hu (hl u (by rw [hu]; exact hs))

/-- GRH for Dirichlet L-functions, in Mathlib's terms: every zero of `L(s, χ)` in the open
critical strip has real part 1/2, for every modulus and every character. -/
def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Bach's theorem (Math. Comp. 55, 1990), as a statement. Not proved here. -/
def BachTheorem : Prop := GRH → BachBound

/-- The primes in binary. -/
def PRIMES : Language Bool :=
  {x | ∃ p : ℕ, p.Prime ∧ PEqualNP.CircuitLowerBounds.encodeNat p = x}

/-- that PRIMES is in P on the project's machines, as a statement. Not proved here: it needs the
running-time side (modular powers by repeated squaring on the project's Turing machines). -/
def PrimesInP : Prop := PRIMES ∈ PEqualNP.Library.P

/-- The conditional chain, the part that is proved: GRH and Bach's theorem give a correct test
with polynomially many bases. -/
theorem miller_of_grh (hBach : BachTheorem) (hG : GRH) (n : ℕ) (hn : 1 < n) (hodd : Odd n) :
    n.Prime ↔ ∀ a : ℕ, 1 ≤ a → a < n → (a : ℝ) < 2 * (Real.log n) ^ 2 → SPP n a :=
  miller_correct (hBach hG) n hn hodd

end SP53

#print axioms SP53.miller_correct
#print axioms SP53.liars_proper

-- End of miller-grh/lean/Miller.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_24afba18
