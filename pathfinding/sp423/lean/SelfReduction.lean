import Mathlib

/-
  pathfinding/sp423/lean/SelfReduction.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_6390366d.
-/

/-!
# Block-recursion self-reduction of iterated monoid products

A known result (Koucký 2009; Allender–Koucký; Chen–Tell, Theorem 19), formalized without a
circuit model. A `Plan` is a tree: a leaf of arity `m` is one device on `m` consecutive inputs, a
node is one device applied to the outputs of its children; a device on `m` inputs costs `c m`.

* T1 `Plan.eval_eq_prod`: if the device computes the product of its inputs, so does every plan
  (associativity).
* T2 `alpha_closed`, `alpha_layer`, `alpha_strictMono`, `alpha_tendsto`, `firstIdx_eq`,
  `firstIdx_sub_one_le`: the exponent recursion and its first index `D` with `alpha D ≥ 1`.
* T3 `blockPlan_spec`, `selfReduction_count`, `selfReduction`: for `c m ≤ m ^ k` (`k ≥ 2`) and
  `eps > 0`, every `n ≥ 1` has a plan of arity `n`, depth at most `D - 1`, and cost at most
  `(D - 1) * 2 ^ (k + 1) * n ^ (1 + eps)`.
* T4 `depthBudget`: depth `t` suffices for the exponent `1 + 1 / (exp (t / k) - 1)`.

Not modelled: bit encodings of monoid elements, the circuit class, promise problems.
-/

open Real Filter Topology

namespace SelfReduction

/-! ## 1. Plans and correctness -/

inductive Plan where
  | leaf (m : ℕ)
  | node (children : List Plan)

namespace Plan

/-- Number of inputs. -/
def arity : Plan → ℕ
  | leaf m => m
  | node cs => (cs.map arity).sum

/-- Number of device layers on the longest root-to-leaf path. -/
def depth : Plan → ℕ
  | leaf _ => 1
  | node cs => 1 + (cs.map depth).foldr max 0

/-- Total cost when a device on `m` inputs costs `c m`. -/
def cost (c : ℕ → ℕ) : Plan → ℕ
  | leaf m => c m
  | node cs => c cs.length + (cs.map (cost c)).sum

mutual
/-- Evaluation with a black-box device `dev`: a leaf applies `dev` to its block of inputs; a node
splits its inputs along the children's arities and applies `dev` to the children's values. -/
def eval {M : Type*} (dev : List M → M) : Plan → List M → M
  | leaf _, L => dev L
  | node cs, L => dev (evalList dev cs L)
/-- The values of consecutive children on consecutive blocks of the input list. -/
def evalList {M : Type*} (dev : List M → M) : List Plan → List M → List M
  | [], _ => []
  | p :: ps, L => eval dev p (L.take p.arity) :: evalList dev ps (L.drop p.arity)
end

mutual
/-- **T1.** If the device computes the product of its inputs, every plan does. -/
theorem eval_eq_prod {M : Type*} [Monoid M] (dev : List M → M) (hdev : ∀ L, dev L = L.prod) :
    ∀ (p : Plan) (L : List M), L.length = p.arity → p.eval dev L = L.prod
  | leaf _, L, _ => by simp [eval, hdev]
  | node cs, L, h => by
      rw [eval, hdev, evalList_prod dev hdev cs L (by simpa [arity] using h)]
theorem evalList_prod {M : Type*} [Monoid M] (dev : List M → M) (hdev : ∀ L, dev L = L.prod) :
    ∀ (cs : List Plan) (L : List M), L.length = (cs.map arity).sum →
      (evalList dev cs L).prod = L.prod
  | [], L, h => by simp_all [evalList]
  | p :: ps, L, h => by
      simp only [List.map_cons, List.sum_cons] at h
      rw [evalList, List.prod_cons, eval_eq_prod dev hdev p _ (by simp; omega),
        evalList_prod dev hdev ps _ (by simp; omega), List.prod_take_mul_prod_drop]
end

/-- T1 with the monoid product itself as the device. -/
theorem eval_prod_eq_prod {M : Type*} [Monoid M] (p : Plan) (L : List M)
    (h : L.length = p.arity) : p.eval List.prod L = L.prod :=
  eval_eq_prod List.prod (fun _ => rfl) p L h

end Plan

open Plan

/-! ## 3a. Greedy block plans (combinatorics, no reals) -/

/-- `ceil (n / C)`, written with an explicit remainder test. -/
def cdiv (n C : ℕ) : ℕ := n / C + if n % C = 0 then 0 else 1

/-- Split `n` consecutive inputs into blocks of size `C`, and a last shorter block if any. -/
def chunks (C n : ℕ) : List ℕ :=
  List.replicate (n / C) C ++ if n % C = 0 then [] else [n % C]

lemma chunks_length (C n : ℕ) : (chunks C n).length = cdiv n C := by
  unfold chunks cdiv; split_ifs <;> simp

lemma chunks_sum (C n : ℕ) : (chunks C n).sum = n := by
  unfold chunks
  split_ifs with h
  · simp [List.sum_replicate, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
  · simp [List.sum_replicate, Nat.div_add_mod']

lemma mem_chunks {C n m : ℕ} (hC : 0 < C) (hm : m ∈ chunks C n) : 1 ≤ m ∧ m ≤ C := by
  unfold chunks at hm
  split_ifs at hm with h
  · simp only [List.append_nil, List.mem_replicate] at hm; omega
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hm
    rcases hm with hm | hm
    · omega
    · have := Nat.mod_lt n hC; omega

lemma cdiv_zero (C : ℕ) : cdiv 0 C = 0 := by simp [cdiv]

lemma cdiv_eq_one {n C : ℕ} (h1 : 1 ≤ n) (h : n ≤ C) : cdiv n C = 1 := by
  unfold cdiv
  rcases h.lt_or_eq with h | rfl
  · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; omega
  · simp [Nat.div_self (by omega : 0 < n)]

lemma one_le_cdiv {n C : ℕ} (h1 : 1 ≤ n) : 1 ≤ cdiv n C := by
  unfold cdiv
  split_ifs with h
  · have := Nat.div_add_mod n C
    rw [h, add_zero] at this
    rcases Nat.eq_zero_or_pos (n / C) with h0 | h0
    · rw [h0, mul_zero] at this; omega
    · omega
  · exact Nat.le_add_left _ _

lemma cdiv_le {n C a : ℕ} (hC : 0 < C) (h : n ≤ a * C) : cdiv n C ≤ a := by
  unfold cdiv
  split_ifs with hm
  · simpa using Nat.div_le_of_le_mul (by linarith [mul_comm a C] : n ≤ C * a)
  · have hlt : n < a * C := by
      rcases h.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [h]; simp) hm
    have := (Nat.div_lt_iff_lt_mul hC).2 hlt
    omega

lemma cdiv_add_of_dvd {M s C : ℕ} (hC : 0 < C) (h : C ∣ M) :
    cdiv (M + s) C = M / C + cdiv s C := by
  obtain ⟨q, rfl⟩ := h
  unfold cdiv
  rw [Nat.mul_add_div hC, Nat.mul_add_mod, Nat.mul_div_cancel_left _ hC]
  ring

lemma cdiv_of_dvd {M C : ℕ} (hC : 0 < C) (h : C ∣ M) : cdiv M C = M / C := by
  simpa [cdiv_zero] using cdiv_add_of_dvd (s := 0) hC h

lemma cdiv_le_real {n C : ℕ} : ((cdiv n C : ℕ) : ℝ) ≤ (n : ℝ) / C + 1 := by
  have h1 : cdiv n C ≤ n / C + 1 := by unfold cdiv; split_ifs <;> omega
  have h2 : ((n / C : ℕ) : ℝ) ≤ (n : ℝ) / C := Nat.cast_div_le
  calc ((cdiv n C : ℕ) : ℝ) ≤ ((n / C + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (n : ℝ) / C + 1 := by push_cast; linarith

/-- Capacity of a level-`j` device with `r` levels below it: `w j * w (j+1) * ... * w (j+r)`. -/
def cap (w : ℕ → ℕ) (j r : ℕ) : ℕ := ∏ i ∈ Finset.range (r + 1), w (j + i)

lemma cap_zero (w : ℕ → ℕ) (j : ℕ) : cap w j 0 = w j := by simp [cap]

lemma cap_succ (w : ℕ → ℕ) (j r : ℕ) : cap w j (r + 1) = w j * cap w (j + 1) r := by
  unfold cap
  rw [Finset.prod_range_succ', mul_comm]
  simp only [add_zero]
  congr 1
  exact Finset.prod_congr rfl (fun _ _ => by congr 1; omega)

lemma cap_pos {w : ℕ → ℕ} (hw : ∀ i, 1 ≤ w i) (j r : ℕ) : 0 < cap w j r :=
  Finset.prod_pos (fun _ _ => hw _)

/-- The greedy block plan: a level-`j` device with `r` levels below splits its `n` inputs into
blocks of the capacity of a level-`(j+1)` device. -/
def build (w : ℕ → ℕ) : ℕ → ℕ → ℕ → Plan
  | _, 0, n => .leaf n
  | j, r + 1, n => .node ((chunks (cap w (j + 1) r) n).map (build w (j + 1) r))

lemma arity_build (w : ℕ → ℕ) : ∀ r j n, (build w j r n).arity = n
  | 0, j, n => by simp [build, arity]
  | r + 1, j, n => by
      simp only [build, arity, List.map_map]
      have : (arity ∘ build w (j + 1) r) = id := funext (fun m => arity_build w r (j + 1) m)
      rw [this, List.map_id, chunks_sum]

lemma foldr_max_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldr_cons]
      exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma depth_build (w : ℕ → ℕ) : ∀ r j n, (build w j r n).depth ≤ r + 1
  | 0, j, n => by simp [build, depth]
  | r + 1, j, n => by
      simp only [build, depth, List.map_map]
      have : (List.map (depth ∘ build w (j + 1) r) (chunks (cap w (j + 1) r) n)).foldr max 0
          ≤ r + 1 := foldr_max_le (by
            intro x hx
            obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
            exact depth_build w r (j + 1) m)
      omega

/-- The level-by-level cost bound: level `j + i` has at most `cdiv n (capacity)` devices, each
of cost at most `w (j + i) ^ k`. -/
def bnd (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | j, 0, n => cdiv n (w j) * w j ^ k
  | j, r + 1, n => cdiv n (cap w j (r + 1)) * w j ^ k + bnd k w (j + 1) r n

lemma bnd_zero_right (k : ℕ) (w : ℕ → ℕ) : ∀ r j, bnd k w j r 0 = 0
  | 0, j => by simp [bnd, cdiv_zero]
  | r + 1, j => by simp [bnd, cdiv_zero, bnd_zero_right k w r (j + 1)]

lemma bnd_add (k : ℕ) {w : ℕ → ℕ} (hw : ∀ i, 1 ≤ w i) :
    ∀ r j M s, cap w j r ∣ M → bnd k w j r (M + s) = bnd k w j r M + bnd k w j r s
  | 0, j, M, s, h => by
      rw [cap_zero] at h
      simp only [bnd]
      rw [cdiv_add_of_dvd (hw j) h, cdiv_of_dvd (hw j) h]
      ring
  | r + 1, j, M, s, h => by
      have hP := cap_pos hw j (r + 1)
      have h' : cap w (j + 1) r ∣ M := (Dvd.intro_left _ (cap_succ w j r).symm).trans h
      simp only [bnd]
      rw [cdiv_add_of_dvd hP h, cdiv_of_dvd hP h, bnd_add k hw r (j + 1) M s h']
      ring

lemma bnd_mul (k : ℕ) {w : ℕ → ℕ} (hw : ∀ i, 1 ≤ w i) (r j C : ℕ) (hC : cap w j r ∣ C) :
    ∀ q, bnd k w j r (C * q) = q * bnd k w j r C
  | 0 => by simp [bnd_zero_right]
  | q + 1 => by
      rw [mul_add, mul_one, bnd_add k hw r j _ _ (hC.trans (dvd_mul_right C q)),
        bnd_mul k hw r j C hC q]
      ring

lemma bnd_chunks (k : ℕ) {w : ℕ → ℕ} (hw : ∀ i, 1 ≤ w i) (r j n : ℕ) :
    ((chunks (cap w j r) n).map (bnd k w j r)).sum = bnd k w j r n := by
  set C := cap w j r with hCdef
  have hsplit : n = C * (n / C) + n % C := (Nat.div_add_mod n C).symm
  have hadd : bnd k w j r n = bnd k w j r (C * (n / C)) + bnd k w j r (n % C) := by
    conv_lhs => rw [hsplit]
    exact bnd_add k hw r j _ _ (dvd_mul_right C _)
  rw [hadd, bnd_mul k hw r j C dvd_rfl]
  unfold chunks
  split_ifs with h
  · simp [List.sum_replicate, h, bnd_zero_right]
  · simp [List.sum_replicate]

/-- The cost of a greedy block plan is at most the level-by-level bound. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp423/lean/SelfReduction.lean · wm__gh_jkivilin_6390366d_1
lemma cost_build {k : ℕ} {c : ℕ → ℕ} (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k) {w : ℕ → ℕ}
    (hw : ∀ i, 1 ≤ w i) :
    ∀ r j n, 1 ≤ n → n ≤ cap w j r → (build w j r n).cost c ≤ bnd k w j r n
  | 0, j, n, h1, h2 => by
      rw [cap_zero] at h2
      simp only [build, cost, bnd, cdiv_eq_one h1 h2, one_mul]
      exact (hc n h1).trans (Nat.pow_le_pow_left h2 k)
  | r + 1, j, n, h1, h2 => by
      have hC := cap_pos hw (j + 1) r
      simp only [build, cost, bnd, List.length_map, chunks_length, List.map_map]
      rw [cdiv_eq_one h1 h2, one_mul]
      have ht : cdiv n (cap w (j + 1) r) ≤ w j :=
        cdiv_le hC (by rw [cap_succ] at h2; exact h2)
      have hdev : c (cdiv n (cap w (j + 1) r)) ≤ w j ^ k :=
        (hc _ (one_le_cdiv h1)).trans (Nat.pow_le_pow_left ht k)
      have hsum : (List.map (cost c ∘ build w (j + 1) r) (chunks (cap w (j + 1) r) n)).sum ≤
          ((chunks (cap w (j + 1) r) n).map (bnd k w (j + 1) r)).sum :=
        List.sum_le_sum (fun m hm => by
          obtain ⟨hm1, hm2⟩ := mem_chunks hC hm
          exact cost_build hc hw r (j + 1) m hm1 hm2)
      rw [bnd_chunks k hw r (j + 1) n] at hsum
      omega

/-! ## 2. The exponent recursion (T2) -/

/-- `alpha k eps 1 = 0` and `alpha k eps (i+1) = (1+eps)/k + (1 - 1/k) * alpha k eps i` for
`i ≥ 1` (`alpha_succ`); the value at `0` is a filler, also `0`. -/
noncomputable def alpha (k : ℕ) (eps : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | i + 2 => (1 + eps) / k + (1 - 1 / k) * alpha k eps (i + 1)

private theorem wm__gh_jkivilin_6390366d_1 : True := trivial

theorem alpha_zero (k : ℕ) (eps : ℝ) : alpha k eps 0 = 0 := rfl

theorem alpha_one (k : ℕ) (eps : ℝ) : alpha k eps 1 = 0 := rfl

theorem alpha_succ (k : ℕ) (eps : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    alpha k eps (i + 1) = (1 + eps) / k + (1 - 1 / k) * alpha k eps i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rfl

/-- **T2(a).** Closed form. -/
theorem alpha_closed (k : ℕ) (eps : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    alpha k eps i = (1 + eps) * (1 - (1 - 1 / (k : ℝ)) ^ (i - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  clear hi
  simp only [Nat.add_sub_cancel]
  induction j with
  | zero => simp [alpha]
  | succ j ih =>
      rw [alpha_succ k eps (by omega), ih, pow_succ]
      ring

lemma cast_k_pos {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) ≤ k := by exact_mod_cast hk

/-- **T2(b).** The layer exponent is the same at every layer: a layer of `n ^ alpha i` devices on
`n ^ (alpha (i+1) - alpha i)` inputs each costs `n ^ (1 + eps)`. -/
theorem alpha_layer (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    alpha k eps i + k * (alpha k eps (i + 1) - alpha k eps i) = 1 + eps := by
  have hk0 : (k : ℝ) ≠ 0 := by have := cast_k_pos hk; positivity
  rw [alpha_succ k eps hi]
  field_simp
  ring

lemma q_pos {k : ℕ} (hk : 2 ≤ k) : 0 < 1 - 1 / (k : ℝ) := by
  have := cast_k_pos hk
  rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma q_lt_one {k : ℕ} (hk : 2 ≤ k) : 1 - 1 / (k : ℝ) < 1 := by
  have := cast_k_pos hk
  have : 0 < 1 / (k : ℝ) := by positivity
  linarith

/-- **T2(c)**, monotonicity: `alpha` is strictly increasing from index `1` on. -/
theorem alpha_strictMono (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :
    StrictMono (fun i => alpha k eps (i + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [alpha_closed k eps (by omega : 1 ≤ j + 1), alpha_closed k eps (by omega : 1 ≤ j + 1 + 1)]
  simp only [Nat.add_sub_cancel]
  have h : (1 - 1 / (k : ℝ)) ^ (j + 1) < (1 - 1 / (k : ℝ)) ^ j := by
    rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos (q_pos hk) j) (q_lt_one hk)
  apply mul_lt_mul_of_pos_left _ (by linarith)
  linarith

theorem alpha_mono (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) : Monotone (alpha k eps) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => simp [alpha]
  | succ j => exact (alpha_strictMono k hk eps heps (Nat.lt_succ_self j)).le

theorem alpha_nonneg (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) (i : ℕ) :
    0 ≤ alpha k eps i :=
  (alpha_zero k eps).symm.le.trans (alpha_mono k hk eps heps (Nat.zero_le i))

/-- **T2(c)**, limit: `alpha` tends to `1 + eps`. -/
theorem alpha_tendsto (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) :
    Tendsto (alpha k eps) atTop (𝓝 (1 + eps)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h : Tendsto (fun j : ℕ => (1 + eps) * (1 - (1 - 1 / (k : ℝ)) ^ j)) atTop
      (𝓝 ((1 + eps) * (1 - 0))) :=
    (tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos hk).le (q_lt_one hk))).const_mul _
  simp only [sub_zero, mul_one] at h
  refine h.congr (fun j => ?_)
  rw [alpha_closed k eps (by omega : 1 ≤ j + 1), Nat.add_sub_cancel]

/-- The first index `D` with `alpha D ≥ 1`. The construction uses layers `1, ..., D - 1`. -/
noncomputable def firstIdx (k : ℕ) (eps : ℝ) : ℕ := sInf {i | 1 ≤ alpha k eps i}

/-- `log ((1 + eps) / eps) / log (k / (k - 1))`. -/
noncomputable def layerReal (k : ℕ) (eps : ℝ) : ℝ :=
  log ((1 + eps) / eps) / log ((k : ℝ) / (k - 1))

lemma ratio_gt_one {k : ℕ} (hk : 2 ≤ k) : 1 < (k : ℝ) / (k - 1) := by
  have := cast_k_pos hk
  rw [one_lt_div (by linarith)]; linarith

lemma log_ratio_pos {k : ℕ} (hk : 2 ≤ k) : 0 < log ((k : ℝ) / (k - 1)) :=
  Real.log_pos (ratio_gt_one hk)

/-- `log (k / (k - 1)) ≥ 1 / k`. -/
theorem inv_le_log_ratio {k : ℕ} (hk : 2 ≤ k) : 1 / (k : ℝ) ≤ log ((k : ℝ) / (k - 1)) := by
  have := cast_k_pos hk
  have h := Real.one_sub_inv_le_log_of_pos (by linarith [ratio_gt_one hk] :
    (0 : ℝ) < (k : ℝ) / (k - 1))
  have e : 1 - ((k : ℝ) / (k - 1))⁻¹ = 1 / (k : ℝ) := by
    have : (k : ℝ) - 1 ≠ 0 := by linarith
    have : (k : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

lemma log_eps_pos {eps : ℝ} (heps : 0 < eps) : 0 < log ((1 + eps) / eps) :=
  Real.log_pos ((one_lt_div heps).2 (by linarith))

lemma layerReal_pos {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) : 0 < layerReal k eps :=
  div_pos (log_eps_pos heps) (log_ratio_pos hk)

/-- `alpha (j + 1) ≥ 1` exactly when `j ≥ log ((1 + eps) / eps) / log (k / (k - 1))`. -/
theorem one_le_alpha_succ_iff (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) (j : ℕ) :
    1 ≤ alpha k eps (j + 1) ↔ layerReal k eps ≤ j := by
  have hk2 := cast_k_pos hk
  rw [alpha_closed k eps (by omega : 1 ≤ j + 1), Nat.add_sub_cancel]
  set r : ℝ := (k : ℝ) / (k - 1) with hr
  have hr1 : 1 < r := ratio_gt_one hk
  have hq : 1 - 1 / (k : ℝ) = r⁻¹ := by
    rw [hr, inv_div]
    have : (k : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hq, inv_pow]
  have hR : 0 < r ^ j := pow_pos (by linarith) j
  have e : (1 + eps) * (1 - (r ^ j)⁻¹) = 1 + (r ^ j * eps - (1 + eps)) / r ^ j := by
    field_simp
    ring
  rw [e, le_add_iff_nonneg_right, le_div_iff₀ hR, zero_mul, sub_nonneg, ← div_le_iff₀ heps,
    ← Real.log_le_log_iff (div_pos (by linarith) heps) hR, Real.log_pow, layerReal,
    div_le_iff₀ (log_ratio_pos hk)]

/-- **T2(c)**, the first index in closed form: `D = ⌈log ((1+eps)/eps) / log (k/(k-1))⌉ + 1`. -/
theorem firstIdx_eq (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :
    firstIdx k eps = ⌈layerReal k eps⌉₊ + 1 := by
  have hS : {i | 1 ≤ alpha k eps i} = Set.Ici (⌈layerReal k eps⌉₊ + 1) := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    cases i with
    | zero => simp [alpha_zero]
    | succ j => rw [one_le_alpha_succ_iff k hk eps heps, ← Nat.ceil_le]; omega
  unfold firstIdx
  rw [hS, csInf_Ici]

theorem two_le_firstIdx (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :
    2 ≤ firstIdx k eps := by
  have := Nat.ceil_pos.2 (layerReal_pos hk heps)
  rw [firstIdx_eq k hk eps heps]; omega

theorem one_le_alpha_firstIdx (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :
    1 ≤ alpha k eps (firstIdx k eps) := by
  rw [firstIdx_eq k hk eps heps, one_le_alpha_succ_iff k hk eps heps]
  exact Nat.le_ceil _

theorem alpha_lt_one_of_lt (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) {i : ℕ}
    (hi : i < firstIdx k eps) : alpha k eps i < 1 := by
  cases i with
  | zero => simp [alpha_zero]
  | succ j =>
      by_contra h
      rw [not_lt, one_le_alpha_succ_iff k hk eps heps, ← Nat.ceil_le] at h
      rw [firstIdx_eq k hk eps heps] at hi
      omega

/-- **T2(c)**, the bound on the number of layers `D - 1`. -/
theorem firstIdx_sub_one_le (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :
    firstIdx k eps - 1 = ⌈log ((1 + eps) / eps) / log ((k : ℝ) / (k - 1))⌉₊ ∧
      firstIdx k eps - 1 ≤ ⌈k * log ((1 + eps) / eps)⌉₊ := by
  have hk2 := cast_k_pos hk
  have h1 : firstIdx k eps - 1 = ⌈layerReal k eps⌉₊ := by
    rw [firstIdx_eq k hk eps heps]; omega
  refine ⟨h1, ?_⟩
  rw [h1]
  apply Nat.ceil_mono
  have hA := log_eps_pos heps
  calc layerReal k eps
      ≤ log ((1 + eps) / eps) / (1 / (k : ℝ)) :=
        div_le_div_of_nonneg_left hA.le (by positivity) (inv_le_log_ratio hk)
    _ = k * log ((1 + eps) / eps) := by field_simp


/-! ## 3b. The count (T3) -/

/-- Exponents of the construction: `beta i = alpha i` for `i < D`, and `1` from `D` on. -/
noncomputable def beta (k : ℕ) (eps : ℝ) (i : ℕ) : ℝ :=
  if i < firstIdx k eps then alpha k eps i else 1

/-- Fan-in of a level-`i` device when there are `n` inputs: `⌈n ^ (beta (i+1) - beta i)⌉`.
At the bottom level `D - 1` this is the block size `⌈n ^ (1 - alpha (D-1))⌉`. -/
noncomputable def width (k : ℕ) (eps : ℝ) (n : ℕ) (i : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (beta k eps (i + 1) - beta k eps i)⌉₊

/-- The plan of T3 for `n` inputs: device levels `1, ..., D - 1`, greedy blocks. -/
noncomputable def blockPlan (k : ℕ) (eps : ℝ) (n : ℕ) : Plan :=
  build (width k eps n) 1 (firstIdx k eps - 2) n

lemma beta_nonneg {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) (i : ℕ) :
    0 ≤ beta k eps i := by
  unfold beta
  split_ifs
  · exact alpha_nonneg k hk eps heps i
  · norm_num

lemma beta_le_succ {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) (i : ℕ) :
    beta k eps i ≤ beta k eps (i + 1) := by
  unfold beta
  split_ifs with h1 h2 h2
  · exact alpha_mono k hk eps heps (Nat.le_succ i)
  · exact (alpha_lt_one_of_lt k hk eps heps h1).le
  · exfalso; omega
  · exact le_rfl

lemma beta_one {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) : beta k eps 1 = 0 := by
  have := two_le_firstIdx k hk eps heps
  have h1 : 1 < firstIdx k eps := by omega
  simp [beta, h1, alpha_one]

lemma beta_firstIdx (k : ℕ) (eps : ℝ) : beta k eps (firstIdx k eps) = 1 := by
  simp [beta]

/-- The cost exponent of every level is at most `1 + eps` (from T2(b)). -/
lemma beta_layer {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) {j : ℕ} (hj1 : 1 ≤ j)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp423/lean/SelfReduction.lean · wm__gh_jkivilin_6390366d_2
    (hjD : j < firstIdx k eps) :
    beta k eps j + k * (beta k eps (j + 1) - beta k eps j) ≤ 1 + eps := by
  have hb : beta k eps j = alpha k eps j := by simp [beta, hjD]
  have hb1 : beta k eps (j + 1) ≤ alpha k eps (j + 1) := by
    unfold beta
    split_ifs with h
    · exact le_rfl
    · have : j + 1 = firstIdx k eps := by omega
      rw [this]; exact one_le_alpha_firstIdx k hk eps heps
  have h := alpha_layer k hk eps hj1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (k : ℝ) * (beta k eps (j + 1) - alpha k eps j) ≤
      k * (alpha k eps (j + 1) - alpha k eps j) :=
    mul_le_mul_of_nonneg_left (by linarith) hk0
  rw [hb]; linarith

private theorem wm__gh_jkivilin_6390366d_2 : True := trivial

lemma width_pos (k : ℕ) (eps : ℝ) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) : 1 ≤ width k eps n i :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

/-- Capacities telescope: `cap j r ≥ n ^ (beta (j + r + 1) - beta j)`. -/
lemma cap_width_ge (k : ℕ) (eps : ℝ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∀ r, (n : ℝ) ^ (beta k eps (j + r + 1) - beta k eps j) ≤ (cap (width k eps n) j r : ℝ)
  | 0 => by
      rw [cap_zero]
      exact Nat.le_ceil _
  | r + 1 => by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have ih := cap_width_ge k eps hn j r
      have hcap : cap (width k eps n) j (r + 1) =
          cap (width k eps n) j r * width k eps n (j + r + 1) := by
        unfold cap; rw [Finset.prod_range_succ]; rfl
      have hw : (n : ℝ) ^ (beta k eps (j + r + 1 + 1) - beta k eps (j + r + 1)) ≤
          (width k eps n (j + r + 1) : ℝ) := Nat.le_ceil _
      rw [hcap, Nat.cast_mul]
      calc (n : ℝ) ^ (beta k eps (j + r + 1 + 1) - beta k eps j)
          = (n : ℝ) ^ (beta k eps (j + r + 1) - beta k eps j) *
              (n : ℝ) ^ (beta k eps (j + r + 1 + 1) - beta k eps (j + r + 1)) := by
            rw [← Real.rpow_add hn0]
            congr 1
            ring
        _ ≤ _ := mul_le_mul ih hw (by positivity) (by positivity)

/-- One level of the construction costs at most `2 ^ (k+1) * n ^ (1 + eps)`. -/
lemma level_bound {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) {n : ℕ} (hn : 1 ≤ n)
    {j r : ℕ} (hj : 1 ≤ j) (hjr : j + r + 1 = firstIdx k eps) :
    (cdiv n (cap (width k eps n) j r) : ℝ) * (width k eps n j : ℝ) ^ k ≤
      2 ^ (k + 1) * (n : ℝ) ^ (1 + eps) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb0 : 0 ≤ beta k eps j := beta_nonneg hk heps j
  have hg0 : 0 ≤ beta k eps (j + 1) - beta k eps j := sub_nonneg.2 (beta_le_succ hk heps j)
  have hjD : j < firstIdx k eps := by omega
  have hP : (n : ℝ) ^ (1 - beta k eps j) ≤ (cap (width k eps n) j r : ℝ) := by
    have := cap_width_ge k eps hn j r
    rwa [hjr, beta_firstIdx] at this
  have hPpos : (0 : ℝ) < (n : ℝ) ^ (1 - beta k eps j) := Real.rpow_pos_of_pos hn0 _
  have hcount : (cdiv n (cap (width k eps n) j r) : ℝ) ≤ 2 * (n : ℝ) ^ beta k eps j := by
    have h1 := cdiv_le_real (n := n) (C := cap (width k eps n) j r)
    have h2 : (n : ℝ) / (cap (width k eps n) j r : ℝ) ≤ (n : ℝ) ^ beta k eps j := by
      rw [div_le_iff₀ (by linarith)]
      calc (n : ℝ) = (n : ℝ) ^ beta k eps j * (n : ℝ) ^ (1 - beta k eps j) := by
            rw [← Real.rpow_add hn0]; simp
        _ ≤ (n : ℝ) ^ beta k eps j * (cap (width k eps n) j r : ℝ) :=
            mul_le_mul_of_nonneg_left hP (by positivity)
    have h3 : 1 ≤ (n : ℝ) ^ beta k eps j := Real.one_le_rpow hn' hb0
    linarith
  have hwidth : (width k eps n j : ℝ) ≤ 2 * (n : ℝ) ^ (beta k eps (j + 1) - beta k eps j) := by
    have h1 : (width k eps n j : ℝ) < (n : ℝ) ^ (beta k eps (j + 1) - beta k eps j) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : 1 ≤ (n : ℝ) ^ (beta k eps (j + 1) - beta k eps j) := Real.one_le_rpow hn' hg0
    linarith
  have hwk : (width k eps n j : ℝ) ^ k ≤
      2 ^ k * (n : ℝ) ^ ((beta k eps (j + 1) - beta k eps j) * k) := by
    calc (width k eps n j : ℝ) ^ k
        ≤ (2 * (n : ℝ) ^ (beta k eps (j + 1) - beta k eps j)) ^ k :=
          pow_le_pow_left₀ (by positivity) hwidth k
      _ = 2 ^ k * (n : ℝ) ^ ((beta k eps (j + 1) - beta k eps j) * k) := by
          rw [mul_pow, Real.rpow_mul_natCast hn0.le]
  have hexp : beta k eps j + (beta k eps (j + 1) - beta k eps j) * k ≤ 1 + eps := by
    have := beta_layer hk heps hj hjD; linarith
  calc (cdiv n (cap (width k eps n) j r) : ℝ) * (width k eps n j : ℝ) ^ k
      ≤ (2 * (n : ℝ) ^ beta k eps j) *
          (2 ^ k * (n : ℝ) ^ ((beta k eps (j + 1) - beta k eps j) * k)) :=
        mul_le_mul hcount hwk (by positivity) (by positivity)
    _ = 2 ^ (k + 1) *
          (n : ℝ) ^ (beta k eps j + (beta k eps (j + 1) - beta k eps j) * k) := by
        rw [Real.rpow_add hn0]; ring
    _ ≤ 2 ^ (k + 1) * (n : ℝ) ^ (1 + eps) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' hexp) (by positivity)

lemma bnd_width_le {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) {n : ℕ} (hn : 1 ≤ n) :
    ∀ r j, 1 ≤ j → j + r + 1 = firstIdx k eps →
      (bnd k (width k eps n) j r n : ℝ) ≤ ((r : ℝ) + 1) * (2 ^ (k + 1) * (n : ℝ) ^ (1 + eps))
  | 0, j, hj, hjr => by
      have := level_bound (r := 0) hk heps hn hj hjr
      rw [cap_zero] at this
      simp only [bnd]; push_cast; linarith
  | r + 1, j, hj, hjr => by
      have h1 := level_bound hk heps hn hj hjr
      have h2 := bnd_width_le hk heps hn r (j + 1) (by omega) (by omega)
      simp only [bnd]; push_cast; linarith

lemma n_le_cap {k : ℕ} (hk : 2 ≤ k) {eps : ℝ} (heps : 0 < eps) {n : ℕ} (hn : 1 ≤ n) :
    n ≤ cap (width k eps n) 1 (firstIdx k eps - 2) := by
  have h := cap_width_ge k eps hn 1 (firstIdx k eps - 2)
  have hD := two_le_firstIdx k hk eps heps
  rw [show 1 + (firstIdx k eps - 2) + 1 = firstIdx k eps by omega, beta_firstIdx,
    beta_one hk heps, sub_zero, Real.rpow_one] at h
  exact_mod_cast h

/-- **T3**, explicit form: the plan `blockPlan k eps n` has arity `n`, at most `D - 1` device
levels, and cost at most `(D - 1) * 2 ^ (k + 1) * n ^ (1 + eps)`. -/
theorem blockPlan_spec (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (eps : ℝ) (heps : 0 < eps) (n : ℕ) (hn : 1 ≤ n) :
    (blockPlan k eps n).arity = n ∧ (blockPlan k eps n).depth ≤ firstIdx k eps - 1 ∧
      ((blockPlan k eps n).cost c : ℝ) ≤
        ((firstIdx k eps - 1 : ℕ) : ℝ) * 2 ^ (k + 1) * (n : ℝ) ^ (1 + eps) := by
  have hD := two_le_firstIdx k hk eps heps
  have hw : ∀ i, 1 ≤ width k eps n i := width_pos k eps hn
  refine ⟨arity_build _ _ _ _, ?_, ?_⟩
  · have := depth_build (width k eps n) (firstIdx k eps - 2) 1 n
    unfold blockPlan; omega
  · have h1 := cost_build hc hw (firstIdx k eps - 2) 1 n hn (n_le_cap hk heps hn)
    have h2 := bnd_width_le hk heps hn (firstIdx k eps - 2) 1 le_rfl (by omega)
    have h3 : ((firstIdx k eps - 2 : ℕ) : ℝ) + 1 = ((firstIdx k eps - 1 : ℕ) : ℝ) := by
      rw [show firstIdx k eps - 1 = (firstIdx k eps - 2) + 1 by omega]; push_cast; ring
    unfold blockPlan
    calc ((build (width k eps n) 1 (firstIdx k eps - 2) n).cost c : ℝ)
        ≤ (bnd k (width k eps n) 1 (firstIdx k eps - 2) n : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
      _ = _ := by rw [h3]; ring

/-- **T3.** For `c m ≤ m ^ k` (`m ≥ 1`, `k ≥ 2`) and `eps > 0` there is a constant `C` such that
every `n ≥ 1` has a plan of arity `n`, depth at most `D - 1` and cost at most `C * n ^ (1+eps)`. -/
theorem selfReduction_count (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ p : Plan, p.arity = n ∧ p.depth ≤ firstIdx k eps - 1 ∧
      (p.cost c : ℝ) ≤ C * (n : ℝ) ^ (1 + eps) :=
  ⟨((firstIdx k eps - 1 : ℕ) : ℝ) * 2 ^ (k + 1), fun n hn =>
    ⟨blockPlan k eps n, blockPlan_spec k hk c hc eps heps n hn⟩⟩

/-- T1 and T3 together: the same plans compute the product in every monoid, given a device that
computes the product of its inputs. -/
theorem selfReduction (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ p : Plan, p.arity = n ∧ p.depth ≤ firstIdx k eps - 1 ∧
      (p.cost c : ℝ) ≤ C * (n : ℝ) ^ (1 + eps) ∧
      ∀ (M : Type) [Monoid M] (dev : List M → M), (∀ L, dev L = L.prod) →
        ∀ L : List M, L.length = n → p.eval dev L = L.prod := by
  obtain ⟨C, hC⟩ := selfReduction_count k hk c hc eps heps
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨p, h1, h2, h3⟩ := hC n hn
  exact ⟨p, h1, h2, h3, fun M _ dev hdev L hL => Plan.eval_eq_prod dev hdev p L (hL.trans h1.symm)⟩

/-! ## 4. Depth budget in closed form (T4) -/

/-- **T4.** With `t ≥ 1` device levels the exponent `1 + 1 / (exp (t / k) - 1)` is reachable:
take `eps = 1 / (exp (t / k) - 1)`, so that `(1 + eps) / eps = exp (t / k)` and
`D - 1 ≤ ⌈k * log ((1 + eps) / eps)⌉ = t`. -/
theorem depthBudget (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ p : Plan, p.arity = n ∧ p.depth ≤ t ∧
      (p.cost c : ℝ) ≤ C * (n : ℝ) ^ (1 + 1 / (exp ((t : ℝ) / k) - 1)) := by
  have hk2 := cast_k_pos hk
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htk : 0 < (t : ℝ) / k := div_pos (by linarith) (by linarith)
  have hexp : 1 < exp ((t : ℝ) / k) := Real.one_lt_exp_iff.2 htk
  set eps : ℝ := 1 / (exp ((t : ℝ) / k) - 1) with heps_def
  have heps : 0 < eps := div_pos one_pos (by linarith)
  have hratio : (1 + eps) / eps = exp ((t : ℝ) / k) := by
    have : exp ((t : ℝ) / k) - 1 ≠ 0 := by linarith
    rw [heps_def]; field_simp; ring
  have hD : firstIdx k eps - 1 ≤ t := by
    have h := (firstIdx_sub_one_le k hk eps heps).2
    have hkt : (k : ℝ) * ((t : ℝ) / k) = t := by field_simp
    rwa [hratio, Real.log_exp, hkt, Nat.ceil_natCast] at h
  obtain ⟨C, hC⟩ := selfReduction_count k hk c hc eps heps
  exact ⟨C, fun n hn =>
    let ⟨p, h1, h2, h3⟩ := hC n hn
    ⟨p, h1, h2.trans hD, h3⟩⟩


end SelfReduction

#print axioms SelfReduction.Plan.eval_eq_prod
#print axioms SelfReduction.Plan.eval_prod_eq_prod
#print axioms SelfReduction.alpha_closed
#print axioms SelfReduction.alpha_layer
#print axioms SelfReduction.alpha_strictMono
#print axioms SelfReduction.alpha_tendsto
#print axioms SelfReduction.firstIdx_eq
#print axioms SelfReduction.two_le_firstIdx
#print axioms SelfReduction.one_le_alpha_firstIdx
#print axioms SelfReduction.alpha_lt_one_of_lt
#print axioms SelfReduction.firstIdx_sub_one_le
#print axioms SelfReduction.blockPlan_spec
#print axioms SelfReduction.selfReduction_count
#print axioms SelfReduction.selfReduction
#print axioms SelfReduction.depthBudget

-- End of pathfinding/sp423/lean/SelfReduction.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_6390366d
