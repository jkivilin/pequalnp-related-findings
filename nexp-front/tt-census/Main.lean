import SP307.Census
import SP307.Subst

/-!
# NEXP ⊆ PPoly implies EXP^NP with parallel queries ⊆ PPoly (truth-table form), on the hub's Defs

Route: Buhrman's census argument (Fortnow–Klivans, "NP with Small Advice", Theorem 15), through the census
verifier `SP271.census_card` and the polynomial-time combinators `SP271.PT`.
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-! ## NEW DEFINITIONS (the only new notions of this file) -/

/-- `T` is the membership table of `B` on strings of length `N`: it has `2^N` entries and the entry at
position `tableIndex y` says whether `List.ofFn y` is in `B`. -/
def IsTable (B : Language Bool) (N : ℕ) (T : List Bool) : Prop :=
  T.length = 2 ^ N ∧ ∀ y : Fin N → Bool, (tableFun N T y = true ↔ List.ofFn y ∈ B)

/-- EXP^NP with parallel queries, truth-table form: a polynomial-time decidable set `E` of pairs (an evaluator
that is polynomial in `|x| + 2^N`, so exponential-time in `|x|`) decides `x ∈ L` from `x` and the answers to
ALL questions of length `N = p(|x|)` to one NEXP language `B`. -/
def EXPttNP : Set (Language Bool) :=
  {L | ∃ B ∈ NEXP, ∃ (p : Polynomial ℕ) (E : Set (List Bool × List Bool)),
    DecidableInPolyTime encodePair E ∧
    ∀ x T : List Bool, IsTable B (p.eval x.length) T → (x ∈ L ↔ (x, T) ∈ E)}

/-! ## Polynomial-time pieces -/

/-- A decision procedure on coded pairs gives a polynomial-time decidable pair relation. -/
theorem dec_of_PT (d : List Bool → Bool) (h : PT (fun z => [d z])) :
    DecidableInPolyTime encodePair {q : List Bool × List Bool | d (pr q.1 q.2) = true} := by
  refine ⟨fun q => d (pr q.1 q.2), fun _ => Iff.rfl, ?_⟩
  obtain ⟨c⟩ := cpt_comp cpt_mkpair h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

/-- A string without its last two symbols. -/
def dl2 (y : List Bool) : List Bool := y.dropLast.dropLast

theorem rev_tail (l : List Bool) : l.reverse.tail = l.dropLast.reverse := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · rfl
  · simp

theorem PT_dl2 : PT dl2 := by
  refine (PT.reverse.comp (PT.tail.comp (PT.tail.comp PT.reverse))).congr (fun z => ?_)
  show (z.reverse.tail.tail).reverse = z.dropLast.dropLast
  rw [rev_tail, rev_tail, List.reverse_reverse]

theorem dl2_length_le (y : List Bool) : (dl2 y).length ≤ y.length := by
  simp [dl2]; omega

/-- The first `2^|c|` symbols of `w` (when `w` is that long). -/
def tk (c w : List Bool) : List Bool := (splitPow c.length w).2.2.reverse

theorem tk_ge (c w : List Bool) (h : 2 ^ c.length ≤ w.length) : tk c w = w.take (2 ^ c.length) := by
  unfold tk; rw [splitPow_ge _ _ h]; simp

theorem PT_tk {fc fw : List Bool → List Bool} (hc : PT fc) (hw : PT fw) : PT (fun z => tk (fc z) (fw z)) := by
  have h1 := PT.split hc hw
  refine (PT.reverse.comp (PT.snd.comp (PT.snd.comp (PT.snd.comp h1)))).congr (fun z => ?_)
  obtain ⟨y', hy⟩ := split_run (fc z) (fw z)
  show (sndS (sndS (sndS (step1^[(fw z).length]
    (pr [false] (pr ((fc z).map (fun _ => false)) (pr (fw z) []))))))).reverse = _
  rw [hy]
  simp [tk]

/-- Whether `|w| ≤ 2^(|x|^k) + k`, without writing `2^(|x|^k)`. -/
def lok (k : ℕ) (x w : List Bool) : Bool :=
  !(splitPow (x.length ^ k) w).1 || decide ((splitPow (x.length ^ k) w).2.1.length ≤ k)

theorem lok_iff (k : ℕ) (x w : List Bool) : lok k x w = true ↔ w.length ≤ 2 ^ (x.length ^ k) + k := by
  unfold lok
  by_cases h : 2 ^ (x.length ^ k) ≤ w.length
  · rw [splitPow_ge _ _ h]
    simp
    omega
  · rw [splitPow_lt _ _ (by omega)]
    simp
    omega

theorem PT_lok (k : ℕ) {fx fw : List Bool → List Bool} (hx : PT fx) (hw : PT fw) :
    PT (fun z => [lok k (fx z) (fw z)]) := by
  have hc : PT (fun z => List.replicate ((fx z).length ^ k) true) := PT.pow hx k
  have h1 := PT.split hc hw
  have hreach : PT (fun z => [(splitPow ((fx z).length ^ k) (fw z)).1]) := by
    refine (PT.head.comp (PT.fst.comp h1)).congr (fun z => ?_)
    obtain ⟨y', hy⟩ := split_run (List.replicate ((fx z).length ^ k) true) (fw z)
    show [(fstS (step1^[(fw z).length] (pr [false] (pr ((List.replicate ((fx z).length ^ k) true).map
      (fun _ => false)) (pr (fw z) []))))).headD false] = _
    rw [hy]
    simp
  have hrest : PT (fun z => (splitPow ((fx z).length ^ k) (fw z)).2.1) := by
    refine (PT.fst.comp (PT.snd.comp (PT.snd.comp h1))).congr (fun z => ?_)
    obtain ⟨y', hy⟩ := split_run (List.replicate ((fx z).length ^ k) true) (fw z)
    show fstS (sndS (sndS (step1^[(fw z).length] (pr [false] (pr ((List.replicate ((fx z).length ^ k) true).map
      (fun _ => false)) (pr (fw z) [])))))) = _
    rw [hy]
    simp
  have hle : PT (fun z => [decide ((splitPow ((fx z).length ^ k) (fw z)).2.1.length ≤ k)]) := by
    refine (PT.lenLE (PT.const (List.replicate k true)) hrest).congr (fun z => ?_)
    simp
  refine (PT.not (PT.and hreach (PT.not hle))).congr (fun z => ?_)
  unfold lok
  cases (splitPow ((fx z).length ^ k) (fw z)).1 <;> simp

/-! ## Padding by two symbols -/

/-- `B` read on strings with two extra symbols at the end. -/
def plus2 (B : Language Bool) : Language Bool := {y | dl2 y ∈ B}

theorem plus2_NEXP {B : Language Bool} (hB : B ∈ NEXP) : plus2 B ∈ NEXP := by
  obtain ⟨R0, k, ⟨f, hf, hcpt⟩, hchar⟩ := hB
  let d : List Bool → Bool := fun u => f (dl2 (fstS u), sndS u) && lok k (dl2 (fstS u)) (sndS u)
  have hPT : PT (fun u => [d u]) :=
    PT.and (b := fun u => f (dl2 (fstS u), sndS u)) (c := fun u => lok k (dl2 (fstS u)) (sndS u))
      (PT.of_pair₂ (H := fun q => [f q]) (cpt_of_bool hcpt) (PT_dl2.comp PT.fst) PT.snd)
      (PT_lok k (PT_dl2.comp PT.fst) PT.snd)
  refine ⟨{q | d (pr q.1 q.2) = true}, k, dec_of_PT d hPT, fun y => ?_⟩
  have hd : ∀ w, d (pr y w) = (f (dl2 y, w) && lok k (dl2 y) w) := by
    intro w; simp [d]
  constructor
  · intro hy
    obtain ⟨w, hw, hR⟩ := (hchar (dl2 y)).mp hy
    refine ⟨w, hw.trans ?_, ?_⟩
    · exact Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_left (dl2_length_le y) k)) k
    · show d (pr y w) = true
      rw [hd, Bool.and_eq_true]
      exact ⟨(hf _).mp hR, (lok_iff k _ w).mpr hw⟩
  · rintro ⟨w, -, hR⟩
    have hR' : d (pr y w) = true := hR
    rw [hd, Bool.and_eq_true] at hR'
    exact (hchar (dl2 y)).mpr ⟨w, (lok_iff k _ w).mp hR'.2, (hf _).mpr hR'.1⟩

/-- A table of `plus2 B` at length `N + 2` starts with the table of `B` at length `N`. -/
theorem isTable_plus2 (B : Language Bool) (N : ℕ) (T : List Bool) (h : IsTable (plus2 B) (N + 2) T) :
    IsTable B N (T.take (2 ^ N)) := by
  obtain ⟨hlen, htab⟩ := h
  have hpow : 2 ^ N ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨by rw [List.length_take, hlen]; omega, fun y => ?_⟩
  let y2 : Fin (N + 2) → Bool := fun i => if h : i.val < N then y ⟨i.val, h⟩ else false
  let g : ℕ → ℕ := fun i => if ∃ h : i < N, y ⟨i, h⟩ = true then 2 ^ i else 0
  have hidx : tableIndex y2 = tableIndex y := by
    have e1 : tableIndex y2 = ∑ i : Fin (N + 2), g i.val := by
      unfold tableIndex
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < N
      · simp [y2, g, hi]
      · simp [y2, g, hi]
    have e2 : tableIndex y = ∑ i : Fin N, g i.val := by
      unfold tableIndex
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g, i.isLt]
    rw [e1, e2, Fin.sum_univ_eq_sum_range g (N + 2), Fin.sum_univ_eq_sum_range g N,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have g1 : g N = 0 := by simp [g]
    have g2 : g (N + 1) = 0 := by simp [g]
    rw [g1, g2, add_zero, add_zero]
  have hof : dl2 (List.ofFn y2) = List.ofFn y := by
    have hd : ∀ l : List Bool, dl2 l = l.take (l.length - 2) := by
      intro l
      unfold dl2
      rw [List.dropLast_eq_take, List.dropLast_eq_take, List.take_take, List.length_take]
      congr 1
      omega
    rw [hd, List.length_ofFn, show N + 2 - 2 = N by omega]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have hi : i < N := by simpa using h2
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      simp [y2, hi]
  have hlt := SP271.tableIndex_lt y
  have hget : tableFun N (T.take (2 ^ N)) y = tableFun (N + 2) T y2 := by
    unfold tableFun
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [if_pos hlt]
  rw [hget, htab y2]
  show dl2 (List.ofFn y2) ∈ B ↔ _
  rw [hof]

/-! ## The census, as a certificate for the table -/

theorem census_table (B : Language Bool) (hB : B ∈ NEXP) :
    ∃ (R : Set (List Bool × List Bool)) (a : ℕ), DecidableInPolyTime encodePair R ∧
      ∀ N : ℕ, ∃ c : List Bool, c.length = N + 3 ∧
        (∃ w : List Bool, w.length ≤ 2 ^ (c.length ^ a) + a ∧ (c, w) ∈ R) ∧
        ∀ w : List Bool, (c, w) ∈ R → 2 ^ N ≤ w.length ∧ IsTable B N (w.take (2 ^ N)) := by
  classical
  obtain ⟨R, a, hR, hc⟩ := SP271.census_card (plus2 B) (plus2_NEXP hB)
  refine ⟨R, a, hR, fun N => ?_⟩
  let S : Finset (Fin (N + 2) → Bool) := Finset.univ.filter fun y => List.ofFn y ∈ plus2 B
  obtain ⟨c, hlen, hex, hsound⟩ := hc (N + 2) (by omega) S (fun y => by simp [S])
  refine ⟨c, hlen, hex, fun w hw => ?_⟩
  obtain ⟨h1, U, hU, hcard, htab⟩ := hsound w hw
  have hUS : U = S := Finset.eq_of_subset_of_card_le hU hcard
  have hpow : 2 ^ N ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT : IsTable (plus2 B) (N + 2) (w.take (2 ^ (N + 2))) := by
    refine ⟨by rw [List.length_take]; omega, fun y => ?_⟩
    rw [htab y, hUS]
    simp [S]
  have := isTable_plus2 B N _ hT
  rw [List.take_take, min_eq_left hpow] at this
  exact ⟨hpow.trans h1, this⟩

/-! ## Hardwiring the census -/

/-- Selectors producing `pr x c` from `x`. -/
def selPr (n : ℕ) (c : List Bool) : List (ℕ ⊕ Bool) :=
  (List.range n).flatMap (fun j => [Sum.inr true, Sum.inl j]) ++ Sum.inr false :: c.map Sum.inr

theorem selPr_map (x c : List Bool) : (selPr x.length c).map (selVal x) = pr x c := by
  have hx : x = (List.range x.length).map (fun j => x.getD j false) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem?_eq_getElem h1]
  unfold selPr pr
  rw [List.map_append, List.map_cons, List.map_map, List.map_flatMap]
  have h1 : (c.map (selVal x ∘ Sum.inr)) = c := by
    have : (selVal x ∘ Sum.inr) = id := by funext b; rfl
    rw [this, List.map_id]
  rw [h1]
  congr 1
  conv_rhs => rw [hx, List.flatMap_map]
  rfl

theorem selPr_valid (n : ℕ) (c : List Bool) : ∀ s ∈ selPr n c, ∀ j, s = Sum.inl j → j < n := by
  intro s hs j hj
  subst hj
  unfold selPr at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp h
    simp at hmem
    rw [hmem]; exact List.mem_range.mp hi
  · simp at h

theorem selPr_length (n : ℕ) (c : List Bool) : (selPr n c).length = 2 * n + 1 + c.length := by
  have h := congrArg List.length (selPr_map (List.replicate n false) c)
  rw [List.length_map, List.length_replicate, pr_length, List.length_replicate] at h
  exact h

/-! ## The main theorem -/

/-- **If NEXP has polynomial-size circuits, so does EXP^NP with parallel queries (truth-table form).** -/
theorem main (hNP : NEXP ⊆ PPoly) : EXPttNP ⊆ PPoly := by
  rintro L ⟨B, hB, p, E, ⟨fE, hfE, hcE⟩, hL⟩
  obtain ⟨R, a, ⟨fR, hfR, hcR⟩, hcen⟩ := census_table B hB
  let d2 : List Bool → Bool := fun u =>
    fR (sndS (fstS u), sndS u) && fE (fstS (fstS u), tk (sndS (fstS u)).tail.tail.tail (sndS u))
  have hPT : PT (fun u => [d2 u]) :=
    PT.and (b := fun u => fR (sndS (fstS u), sndS u))
      (c := fun u => fE (fstS (fstS u), tk (sndS (fstS u)).tail.tail.tail (sndS u)))
      (PT.of_pair₂ (H := fun q => [fR q]) (cpt_of_bool hcR) (PT.snd.comp PT.fst) PT.snd)
      (PT.of_pair₂ (H := fun q => [fE q]) (cpt_of_bool hcE) (PT.fst.comp PT.fst)
        (PT_tk (PT.tail.comp (PT.tail.comp (PT.tail.comp (PT.snd.comp PT.fst)))) PT.snd))
  let B2 : Language Bool := {z | ∃ w : List Bool, w.length ≤ 2 ^ (z.length ^ a) + a ∧
    (z, w) ∈ {q : List Bool × List Bool | d2 (pr q.1 q.2) = true}}
  have hB2 : B2 ∈ NEXP := ⟨_, a, dec_of_PT d2 hPT, fun z => Iff.rfl⟩
  obtain ⟨P2, hP2⟩ := hNP hB2
  let M : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + p
  refine ⟨M + P2.comp M, fun n => ?_⟩
  obtain ⟨c, hclen, ⟨w0, hw0len, hw0R⟩, hsound⟩ := hcen (p.eval n)
  have hM : M.eval n = 2 * n + 1 + c.length := by
    simp [M, hclen]; omega
  obtain ⟨C, hfan, hsize, hdec⟩ := hP2 (2 * n + 1 + c.length)
  have hd2 : ∀ x w, d2 (pr (pr x c) w) = (fR (c, w) && fE (x, tk c.tail.tail.tail w)) := by
    intro x w; simp [d2]
  have htl : c.tail.tail.tail.length = p.eval n := by simp [hclen]
  have key : ∀ x : List Bool, x.length = n → (pr x c ∈ B2 ↔ x ∈ L) := by
    intro x hx
    have hE : ∀ w, (c, w) ∈ R → (fE (x, tk c.tail.tail.tail w) = true ↔ x ∈ L) := by
      intro w hw
      obtain ⟨h1, h2⟩ := hsound w hw
      rw [tk_ge _ _ (by rw [htl]; exact h1), htl, ← hfE]
      exact (hL x _ (by rw [hx]; exact h2)).symm
    constructor
    · rintro ⟨w, -, hw⟩
      have hw' : d2 (pr (pr x c) w) = true := hw
      rw [hd2, Bool.and_eq_true] at hw'
      exact (hE w ((hfR _).mpr hw'.1)).mp hw'.2
    · intro hxL
      refine ⟨w0, hw0len.trans ?_, ?_⟩
      · refine Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left ?_ a)) a
        rw [pr_length]; omega
      · show d2 (pr (pr x c) w0) = true
        rw [hd2, Bool.and_eq_true]
        exact ⟨(hfR _).mp hw0R, (hE w0 hw0R).mpr hxL⟩
  refine ⟨subst C n (selPr n c), subst_fanIn C n _ hfan, ?_, ?_⟩
  · rw [subst_size, selPr_length]
    show _ ≤ (M + P2.comp M).eval n
    rw [Polynomial.eval_add, Polynomial.eval_comp, hM]
    exact Nat.add_le_add_left hsize _
  · intro x hx
    subst hx
    rw [subst_eval C x _ (selPr_valid _ c), selPr_map]
    exact (hdec (pr x c) (by rw [pr_length])).trans (key x rfl)

end SP307

#print axioms SP307.main
