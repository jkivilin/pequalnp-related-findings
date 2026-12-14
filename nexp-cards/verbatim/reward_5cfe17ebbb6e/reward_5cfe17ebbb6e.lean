import Mathlib
/-
  nexp-cards/verbatim/reward_5cfe17ebbb6e/reward_5cfe17ebbb6e.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_3005fb9f.
-/

open Finset

/-! Card 5cfe17ebbb6e: the author's statement `reward`, verbatim, proved by an explicit step-function
certificate on the 34 cells `cell x = min ⌊32x+1⌋₊ 33`. Tables are in units of `1/(7·2^20)`; they were produced
by `gen.py`. The finite checks are proved by `decide`. -/

namespace SP270R

noncomputable def cell (x : ℝ) : ℕ := min ⌊32 * x + 1⌋₊ 33

def dm (i j : ℕ) : ℕ := if j = 33 then 32 else min 32 (j + 1 - i)

theorem cell_le (x : ℝ) : cell x ≤ 33 := min_le_right _ _

theorem cell_lb (x : ℝ) (hx : -1/32 ≤ x) : (cell x : ℝ) ≤ 32 * x + 1 := by
  have h0 : (0:ℝ) ≤ 32 * x + 1 := by linarith
  calc (cell x : ℝ) ≤ (⌊32 * x + 1⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
    _ ≤ 32 * x + 1 := Nat.floor_le h0

theorem cell_ub (x : ℝ) (h : cell x ≤ 32) : 32 * x + 1 < cell x + 1 := by
  have e : cell x = ⌊32 * x + 1⌋₊ := by
    unfold cell at h ⊢
    omega
  rw [e]
  exact Nat.lt_floor_add_one _

theorem cell_mono {x y : ℝ} (h : x ≤ y) : cell x ≤ cell y := by
  unfold cell
  exact min_le_min (Nat.floor_mono (by linarith)) le_rfl

theorem cell_top (x : ℝ) : cell x = 33 ↔ 1 ≤ x := by
  constructor
  · intro h
    have h1 : 33 ≤ ⌊32 * x + 1⌋₊ := by unfold cell at h; omega
    have h2 := (Nat.le_floor_iff' (by norm_num)).mp h1
    push_cast at h2
    linarith
  · intro h
    have h1 : 33 ≤ ⌊32 * x + 1⌋₊ := Nat.le_floor (by push_cast; linarith)
    unfold cell
    omega

theorem cell_pos (x : ℝ) : 1 ≤ cell x ↔ 0 ≤ x := by
  constructor
  · intro h
    have h1 : 1 ≤ ⌊32 * x + 1⌋₊ := by unfold cell at h; omega
    have h2 := (Nat.le_floor_iff' (by norm_num)).mp h1
    push_cast at h2
    linarith
  · intro h
    have h1 : 1 ≤ ⌊32 * x + 1⌋₊ := Nat.le_floor (by push_cast; linarith)
    unfold cell
    omega

/-- A line that lies below the next-stage cell values at every reachable pair of cells lies below the next
value at every real point. -/
theorem line_le (Ap An B : ℕ → ℕ) (G : ℕ → ℕ → ℕ)
    (hchk : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 → Ap i * 32 + B i * dm i j ≤ 32 * G i j + An i * 32)
    (x δ : ℝ) (hx : -1/32 ≤ x) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (Ap (cell x) : ℝ) - An (cell x) + B (cell x) * δ ≤ G (cell x) (cell (x + δ)) := by
  have hij : cell x ≤ cell (x + δ) := cell_mono (by linarith)
  have hi := cell_le x
  have hj := cell_le (x + δ)
  have hlb := cell_lb x hx
  have hj32 : cell (x + δ) ≤ cell x + 32 := by
    by_cases hc : cell x ≤ 32
    · have hub := cell_ub x hc
      by_contra hcon
      rw [not_le] at hcon
      have h2 := cell_lb (x + δ) (by linarith)
      have h3 : (cell x : ℝ) + 33 ≤ cell (x + δ) := by
        exact_mod_cast (by omega : cell x + 33 ≤ cell (x + δ))
      linarith
    · omega
  have hδ : 32 * δ ≤ (dm (cell x) (cell (x + δ)) : ℝ) := by
    unfold dm
    split_ifs with h33
    · push_cast; linarith
    · have hc : cell (x + δ) ≤ 32 := by omega
      have hub := cell_ub (x + δ) hc
      have e : ((min 32 (cell (x + δ) + 1 - cell x) : ℕ) : ℝ)
          = min (32:ℝ) ((cell (x + δ) : ℝ) + 1 - cell x) := by
        rw [Nat.cast_min, Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [e, le_min_iff]
      constructor <;> linarith
  have hc := hchk _ hi _ hj hij hj32
  have hcR : (Ap (cell x) : ℝ) * 32 + B (cell x) * dm (cell x) (cell (x + δ))
      ≤ 32 * G (cell x) (cell (x + δ)) + An (cell x) * 32 := by exact_mod_cast hc
  have hB : (0:ℝ) ≤ B (cell x) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hδ hB]

/-- One backward step of the certificate. -/
theorem stage (k : ℕ) (hk8 : 8 ≤ k) (hk : k ≤ 13) (F Ap An B : ℕ → ℕ) (G : ℕ → ℕ → ℕ)
    (hchk : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 → Ap i * 32 + B i * dm i j ≤ 32 * G i j + An i * 32)
    (hrel : ∀ i ≤ 32, F i * (16 * (64 - k)) + An i * (16 * (64 - k)) ≤
      Ap i * (16 * (64 - k)) + B i * (16 * k - i - 1))
    (h33 : B 33 = 0 ∧ F 33 + An 33 ≤ Ap 33)
    {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ℕ → ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hxk : ∀ i, -1/32 ≤ x k i) (hyk : ∀ i, x k i ≤ x (k+1) i ∧ x (k+1) i ≤ x k i + 1)
    (hdk : ∀ l : ℝ → ℝ, (∀ u, 0 ≤ l u) →
      0 ≤ ∑ i, w i * l (x k i) * (x (k+1) i - x k i - ((k:ℝ)-2*(x k i+1/32))/(64-k))) :
    ∑ i, w i * (F (cell (x k i)) : ℝ) ≤ ∑ i, w i * (G (cell (x k i)) (cell (x (k+1) i)) : ℝ) := by
  have hd := hdk (fun u => (B (cell u) : ℝ)) (fun u => Nat.cast_nonneg _)
  have hkR : (k:ℝ) ≤ 13 := by exact_mod_cast hk
  have hden : (0:ℝ) < 64 - (k:ℝ) := by linarith
  have key : ∀ i, w i * (F (cell (x k i)) : ℝ) + w i * (B (cell (x k i)) : ℝ) *
      (x (k+1) i - x k i - ((k:ℝ)-2*(x k i+1/32))/(64-k)) ≤
      w i * (G (cell (x k i)) (cell (x (k+1) i)) : ℝ) := by
    intro i
    have hB : (0:ℝ) ≤ B (cell (x k i)) := Nat.cast_nonneg _
    have e : x (k+1) i = x k i + (x (k+1) i - x k i) := by ring
    have hl := line_le Ap An B G hchk (x k i) (x (k+1) i - x k i) (hxk i)
      (by linarith [(hyk i).1]) (by linarith [(hyk i).2])
    rw [← e] at hl
    have hr : (F (cell (x k i)) : ℝ) ≤ (Ap (cell (x k i)) : ℝ) - An (cell (x k i))
        + B (cell (x k i)) * (((k:ℝ)-2*(x k i+1/32))/(64-k)) := by
      by_cases hc : cell (x k i) ≤ 32
      · have hub := cell_ub (x k i) hc
        have hrel' := hrel _ hc
        have c1 : ((64 - k : ℕ) : ℝ) = 64 - (k:ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have c2 : ((16 * k - cell (x k i) - 1 : ℕ) : ℝ) = 16 * (k:ℝ) - cell (x k i) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have h3 : ((F (cell (x k i)) * (16 * (64 - k)) + An (cell (x k i)) * (16 * (64 - k)) : ℕ) : ℝ)
            ≤ ((Ap (cell (x k i)) * (16 * (64 - k)) + B (cell (x k i)) * (16 * k - cell (x k i) - 1) : ℕ) : ℝ) := by
          exact_mod_cast hrel'
        simp only [Nat.cast_add, Nat.cast_mul, c1, c2, Nat.cast_ofNat] at h3
        have hmu : (((k:ℝ)-2*(x k i+1/32))/(64-k)) * (64 - (k:ℝ)) = (k:ℝ)-2*(x k i+1/32) :=
          div_mul_cancel₀ _ hden.ne'
        have hD : (0:ℝ) < 16 * (64 - (k:ℝ)) := by linarith
        have h5 : (F (cell (x k i)) : ℝ) * (16 * (64 - (k:ℝ))) ≤ ((Ap (cell (x k i)) : ℝ) - An (cell (x k i))
            + B (cell (x k i)) * (((k:ℝ)-2*(x k i+1/32))/(64-k))) * (16 * (64 - (k:ℝ))) := by
          have h6 : 16 * (k:ℝ) - cell (x k i) - 1 ≤ 16 * ((((k:ℝ)-2*(x k i+1/32))/(64-k)) * (64 - (k:ℝ))) := by
            rw [hmu]; linarith
          nlinarith [mul_le_mul_of_nonneg_left h6 hB]
        exact le_of_mul_le_mul_right h5 hD
      · have h33' : cell (x k i) = 33 := by have := cell_le (x k i); omega
        rw [h33']
        have hb0 : (B 33 : ℝ) = 0 := by exact_mod_cast h33.1
        have ha : ((F 33 + An 33 : ℕ) : ℝ) ≤ (Ap 33 : ℝ) := by exact_mod_cast h33.2
        push_cast at ha
        rw [hb0]
        linarith
    have hp : (F (cell (x k i)) : ℝ) + B (cell (x k i)) *
        (x (k+1) i - x k i - ((k:ℝ)-2*(x k i+1/32))/(64-k)) ≤ G (cell (x k i)) (cell (x (k+1) i)) := by
      have e2 : (B (cell (x k i)) : ℝ) * (x (k+1) i - x k i - ((k:ℝ)-2*(x k i+1/32))/(64-k))
          = B (cell (x k i)) * (x (k+1) i - x k i) - B (cell (x k i)) * (((k:ℝ)-2*(x k i+1/32))/(64-k)) := by
        ring
      rw [e2]
      linarith
    have e3 : w i * (F (cell (x k i)) : ℝ) + w i * (B (cell (x k i)) : ℝ) *
        (x (k+1) i - x k i - ((k:ℝ)-2*(x k i+1/32))/(64-k))
        = w i * ((F (cell (x k i)) : ℝ) + B (cell (x k i)) *
        (x (k+1) i - x k i - ((k:ℝ)-2*(x k i+1/32))/(64-k))) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left hp (hw i)
  calc ∑ i, w i * (F (cell (x k i)) : ℝ)
      ≤ ∑ i, (w i * (F (cell (x k i)) : ℝ) + w i * (B (cell (x k i)) : ℝ) *
        (x (k+1) i - x k i - ((k:ℝ)-2*(x k i+1/32))/(64-k))) := by
        rw [Finset.sum_add_distrib]; linarith
    _ ≤ ∑ i, w i * (G (cell (x k i)) (cell (x (k+1) i)) : ℝ) := Finset.sum_le_sum (fun i _ => key i)


def F8 (i : ℕ) : ℕ := ([2728806, 3145994, 3149088, 3169095, 3222507, 3302354, 3388082, 3473809, 3559537, 3647322, 3735949, 3824541, 3913091, 4004813, 4096356, 4187688, 4278773, 4372420, 4465392, 4557566, 4648781, 4738839, 4828845, 4916490, 5001342, 5082927, 5160786, 5234620, 5304563, 5371093, 5435258, 5496447, 5553687, 7340032] : List ℕ).getD i 0
def Ap8 (i : ℕ) : ℕ := ([2297182, 3143785, 3121696, 2996332, 2874519, 2914993, 3003896, 3092798, 3181701, 3273099, 3365564, 3458045, 3550543, 3647106, 3743626, 3840095, 3936500, 4036612, 4136334, 4235581, 4334240, 4432164, 4531214, 4628259, 4722810, 4814266, 4901927, 4985140, 5063814, 5138878, 5204016, 5275217, 5341824, 7340032] : List ℕ).getD i 0
def An8 (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0
def B8 (i : ℕ) : ℕ := ([3045161, 15712, 196352, 1248352, 2534944, 2844885, 2844885, 2844885, 2844885, 2841558, 2836456, 2830869, 2824723, 2811457, 2796869, 2780751, 2762856, 2735310, 2704925, 2671283, 2633914, 2592276, 2539792, 2483228, 2422960, 2360004, 2296416, 2235347, 2178904, 2123114, 2136015, 2064814, 1998208, 0] : List ℕ).getD i 0
def F9 (i : ℕ) : ℕ := ([2392344, 3145728, 3145728, 3145728, 3145749, 3146240, 3152376, 3191387, 3270604, 3361898, 3454204, 3546510, 3638816, 3734965, 3831029, 3926994, 4022840, 4122091, 4220863, 4319059, 4416550, 4513173, 4610583, 4705860, 4798528, 4888017, 4973690, 5054995, 5131905, 5205226, 5276149, 5342344, 5404268, 7340032] : List ℕ).getD i 0
def Ap9 (i : ℕ) : ℕ := ([1862020, 3145728, 3145728, 3145728, 3143743, 3114290, 3120657, 2987936, 2854947, 2895146, 2990935, 3086724, 3182513, 3283335, 3384185, 3485069, 3585991, 3691931, 3797727, 3903341, 4008722, 4113797, 4221587, 4327885, 4432222, 4533947, 4632162, 4725740, 4814130, 4887514, 4972083, 5051015, 5124854, 7340032] : List ℕ).getD i 0
def An9 (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0
def B9 (i : ℕ) : ℕ := ([3263534, 0, 0, 0, 12704, 203744, 203744, 1316448, 2709472, 3065243, 3065243, 3065243, 3065243, 3057189, 3048241, 3038240, 3026988, 3004294, 2978882, 2950257, 2917800, 2880750, 2829065, 2771818, 2708824, 2640525, 2568762, 2497804, 2431672, 2452517, 2367948, 2289016, 2215177, 0] : List ℕ).getD i 0
def F10 (i : ℕ) : ℕ := ([1964006, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3146125, 3152492, 3193631, 3278302, 3378873, 3479443, 3580014, 3680585, 3785816, 3890818, 3995537, 4099904, 4203821, 4309996, 4414505, 4516873, 4616464, 4712436, 4803797, 4890120, 4973826, 5052306, 5125555, 5194079, 7340032] : List ℕ).getD i 0
def Ap10 (i : ℕ) : ℕ := ([1318707, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3142148, 3088119, 2789224, 2709692, 2814131, 2918569, 3023008, 3127447, 3238829, 3350273, 3461793, 3573409, 3685146, 3802320, 3918817, 4034335, 4148381, 4260076, 4367727, 4471430, 4554744, 4650788, 4740429, 4824288, 7340032] : List ℕ).getD i 0
def An10 (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0
def B10 (i : ℕ) : ℕ := ([3506532, 0, 0, 0, 0, 0, 0, 0, 0, 22912, 373280, 2360864, 3342038, 3342038, 3342038, 3342038, 3342038, 3328151, 3312281, 3293969, 3272605, 3247357, 3201699, 3149080, 3088248, 3018093, 2938645, 2854278, 2761440, 2785288, 2689243, 2599602, 2515744, 0] : List ℕ).getD i 0
def F11 (i : ℕ) : ℕ := ([1428287, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3146444, 3158109, 3231886, 3342834, 3453782, 3564730, 3675678, 3786626, 3902374, 4017226, 4130843, 4242697, 4351909, 4456924, 4557725, 4653266, 4742218, 4825240, 4902905, 7340032] : List ℕ).getD i 0
def Ap11 (i : ℕ) : ℕ := ([654685, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3088800, 2695196, 2740720, 2655391, 2770690, 2885989, 3001288, 3116587, 3241988, 3367596, 3493484, 3619771, 3746662, 3875011, 3974275, 4094481, 4206396, 4310851, 4408566, 7340032] : List ℕ).getD i 0
def An11 (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0
def B11 (i : ℕ) : ℕ := ([3748655, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 303616, 2453440, 2619552, 3689568, 3689568, 3689568, 3689568, 3689568, 3660179, 3624252, 3579344, 3521613, 3444629, 3334208, 3365756, 3245550, 3133635, 3029180, 2931465, 0] : List ℕ).getD i 0
def F12 (i : ℕ) : ℕ := ([771831, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3155216, 3231886, 3356369, 3480854, 3605339, 3729822, 3854307, 3979205, 4098836, 4209921, 4313345, 4409874, 4500175, 7340032] : List ℕ).getD i 0
def Ap12 (i : ℕ) : ℕ := ([0, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3047046, 2385393, 2514856, 2644320, 2773784, 2903247, 3032711, 3154093, 3309128, 3453089, 3587121, 3712218, 3829244, 7340032] : List ℕ).getD i 0
def An12 (i : ℕ) : ℕ := ([121623, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0
def B12 (i : ℕ) : ℕ := ([3891907, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 526304, 4142837, 4142837, 4142837, 4142837, 4142837, 4142837, 4185938, 4030903, 3886942, 3752910, 3627813, 3510787, 0] : List ℕ).getD i 0
def F13 (i : ℕ) : ℕ := ([0, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3162175, 3316536, 3459462, 3592179, 3715744, 3831071, 3938957, 7340032] : List ℕ).getD i 0
def Ap13 (i : ℕ) : ℕ := ([0, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 3145728, 1971322, 2177811, 2369005, 2546541, 2711834, 2866107, 3010427, 7340032] : List ℕ).getD i 0
def An13 (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0
def B13 (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5368709, 5162220, 4971026, 4793490, 4628197, 4473924, 4329604, 0] : List ℕ).getD i 0
def G13 (i j : ℕ) : ℕ := (if 1 ≤ i then 3145728 else 0) + (if j = 33 then 4194304 else 0)

set_option maxRecDepth 100000 in
theorem chk8 : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 →
    Ap8 i * 32 + B8 i * dm i j ≤ 32 * F9 j + An8 i * 32 := by decide
set_option maxRecDepth 100000 in
theorem rel8 : ∀ i ≤ 32, F8 i * (16 * (64 - 8)) + An8 i * (16 * (64 - 8)) ≤
    Ap8 i * (16 * (64 - 8)) + B8 i * (16 * 8 - i - 1) := by decide
theorem top8 : B8 33 = 0 ∧ F8 33 + An8 33 ≤ Ap8 33 := by decide

set_option maxRecDepth 100000 in
theorem chk9 : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 →
    Ap9 i * 32 + B9 i * dm i j ≤ 32 * F10 j + An9 i * 32 := by decide
set_option maxRecDepth 100000 in
theorem rel9 : ∀ i ≤ 32, F9 i * (16 * (64 - 9)) + An9 i * (16 * (64 - 9)) ≤
    Ap9 i * (16 * (64 - 9)) + B9 i * (16 * 9 - i - 1) := by decide
theorem top9 : B9 33 = 0 ∧ F9 33 + An9 33 ≤ Ap9 33 := by decide

set_option maxRecDepth 100000 in
theorem chk10 : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 →
    Ap10 i * 32 + B10 i * dm i j ≤ 32 * F11 j + An10 i * 32 := by decide
set_option maxRecDepth 100000 in
theorem rel10 : ∀ i ≤ 32, F10 i * (16 * (64 - 10)) + An10 i * (16 * (64 - 10)) ≤
    Ap10 i * (16 * (64 - 10)) + B10 i * (16 * 10 - i - 1) := by decide
theorem top10 : B10 33 = 0 ∧ F10 33 + An10 33 ≤ Ap10 33 := by decide

set_option maxRecDepth 100000 in
theorem chk11 : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 →
    Ap11 i * 32 + B11 i * dm i j ≤ 32 * F12 j + An11 i * 32 := by decide
set_option maxRecDepth 100000 in
theorem rel11 : ∀ i ≤ 32, F11 i * (16 * (64 - 11)) + An11 i * (16 * (64 - 11)) ≤
    Ap11 i * (16 * (64 - 11)) + B11 i * (16 * 11 - i - 1) := by decide
theorem top11 : B11 33 = 0 ∧ F11 33 + An11 33 ≤ Ap11 33 := by decide

set_option maxRecDepth 100000 in
theorem chk12 : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 →
    Ap12 i * 32 + B12 i * dm i j ≤ 32 * F13 j + An12 i * 32 := by decide
set_option maxRecDepth 100000 in
theorem rel12 : ∀ i ≤ 32, F12 i * (16 * (64 - 12)) + An12 i * (16 * (64 - 12)) ≤
    Ap12 i * (16 * (64 - 12)) + B12 i * (16 * 12 - i - 1) := by decide
theorem top12 : B12 33 = 0 ∧ F12 33 + An12 33 ≤ Ap12 33 := by decide

set_option maxRecDepth 100000 in
theorem chk13 : ∀ i ≤ 33, ∀ j ≤ 33, i ≤ j → j ≤ i + 32 →
    Ap13 i * 32 + B13 i * dm i j ≤ 32 * G13 i j + An13 i * 32 := by decide
set_option maxRecDepth 100000 in
theorem rel13 : ∀ i ≤ 32, F13 i * (16 * (64 - 13)) + An13 i * (16 * (64 - 13)) ≤
    Ap13 i * (16 * (64 - 13)) + B13 i * (16 * 13 - i - 1) := by decide
theorem top13 : B13 33 = 0 ∧ F13 33 + An13 33 ≤ Ap13 33 := by decide

set_option maxRecDepth 100000 in
theorem low8 : ∀ i ≤ 33, 363 * 7340032 ≤ 1000 * F8 i := by decide

end SP270R

theorem reward {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ℕ → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ k, 8 ≤ k → k ≤ 13 → ∀ i, -1/32 ≤ x k i)
    (hy : ∀ k, 8 ≤ k → k ≤ 13 → ∀ i, x k i ≤ x (k+1) i ∧ x (k+1) i ≤ x k i + 1)
    (hd : ∀ k, 8 ≤ k → k ≤ 13 → ∀ l : ℝ → ℝ, (∀ u, 0 ≤ l u) →
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/verbatim/reward_5cfe17ebbb6e/reward_5cfe17ebbb6e.lean · wm__gh_jkivilin_3005fb9f_1
      0 ≤ ∑ i, w i * l (x k i) * (x (k+1) i - x k i -
         ((k:ℝ)-2*(x k i+1/32))/(64-k))) :
    0.363 ≤ ∑ i, w i * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) +
      (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by
  open SP270R in
  have s8 := stage 8 (by norm_num) (by norm_num) F8 Ap8 An8 B8 (fun _ j => F9 j) chk8 rel8 top8 w x hw
    (hx 8 (by norm_num) (by norm_num)) (hy 8 (by norm_num) (by norm_num)) (hd 8 (by norm_num) (by norm_num))
  have s9 := stage 9 (by norm_num) (by norm_num) F9 Ap9 An9 B9 (fun _ j => F10 j) chk9 rel9 top9 w x hw
    (hx 9 (by norm_num) (by norm_num)) (hy 9 (by norm_num) (by norm_num)) (hd 9 (by norm_num) (by norm_num))
  have s10 := stage 10 (by norm_num) (by norm_num) F10 Ap10 An10 B10 (fun _ j => F11 j) chk10 rel10 top10 w x hw
    (hx 10 (by norm_num) (by norm_num)) (hy 10 (by norm_num) (by norm_num)) (hd 10 (by norm_num) (by norm_num))
  have s11 := stage 11 (by norm_num) (by norm_num) F11 Ap11 An11 B11 (fun _ j => F12 j) chk11 rel11 top11 w x hw
    (hx 11 (by norm_num) (by norm_num)) (hy 11 (by norm_num) (by norm_num)) (hd 11 (by norm_num) (by norm_num))
  have s12 := stage 12 (by norm_num) (by norm_num) F12 Ap12 An12 B12 (fun _ j => F13 j) chk12 rel12 top12 w x hw
    (hx 12 (by norm_num) (by norm_num)) (hy 12 (by norm_num) (by norm_num)) (hd 12 (by norm_num) (by norm_num))
  have s13 := stage 13 (by norm_num) (by norm_num) F13 Ap13 An13 B13 G13 chk13 rel13 top13 w x hw
    (hx 13 (by norm_num) (by norm_num)) (hy 13 (by norm_num) (by norm_num)) (hd 13 (by norm_num) (by norm_num))
  have hlow : (0.363 : ℝ) * 7340032 ≤ ∑ i, w i * (F8 (cell (x 8 i)) : ℝ) := by
    have h1 : ∀ i, w i * ((0.363 : ℝ) * 7340032) ≤ w i * (F8 (cell (x 8 i)) : ℝ) := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have h2 := low8 _ (cell_le (x 8 i))
      have h3 : ((363 * 7340032 : ℕ) : ℝ) ≤ ((1000 * F8 (cell (x 8 i)) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    calc (0.363 : ℝ) * 7340032 = ∑ i, w i * ((0.363 : ℝ) * 7340032) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * (F8 (cell (x 8 i)) : ℝ) := Finset.sum_le_sum (fun i _ => h1 i)
  have hfin : ∑ i, w i * (G13 (cell (x 13 i)) (cell (x 14 i)) : ℝ)
      = 7340032 * ∑ i, w i * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) + (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have e : (G13 (cell (x 13 i)) (cell (x 14 i)) : ℝ)
        = 7340032 * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) + (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by
      unfold G13
      by_cases h1 : 0 ≤ x 13 i <;> by_cases h2 : 1 ≤ x 14 i
      · rw [if_pos ((cell_pos _).mpr h1), if_pos ((cell_top _).mpr h2), if_pos h1, if_pos h2]; norm_num
      · rw [if_pos ((cell_pos _).mpr h1), if_neg (fun h => h2 ((cell_top _).mp h)), if_pos h1, if_neg h2]; norm_num
      · rw [if_neg (fun h => h1 ((cell_pos _).mp h)), if_pos ((cell_top _).mpr h2), if_neg h1, if_pos h2]; norm_num
      · rw [if_neg (fun h => h1 ((cell_pos _).mp h)), if_neg (fun h => h2 ((cell_top _).mp h)), if_neg h1, if_neg h2]
        norm_num
    rw [e]
    ring
  rw [hfin] at s13
  linarith

-- End of nexp-cards/verbatim/reward_5cfe17ebbb6e/reward_5cfe17ebbb6e.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_3005fb9f
