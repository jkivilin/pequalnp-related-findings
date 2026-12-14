#!/usr/bin/env python3
"""SP281 (python3 -I gen_lean.py H BOUND_NUM BOUND_DEN OUT.lean): write the Lean file proving
BOUND_NUM/BOUND_DEN <= reward sum, from cert_H<H>.json (made by gen2.py) and lean/generic.lean.part."""
import sys, json
H = int(sys.argv[1]); BN = int(sys.argv[2]); BD = int(sys.argv[3]); out = sys.argv[4]
CH = int(sys.argv[5]) if len(sys.argv) > 5 else 32
d = json.load(open(f"cert_H{H}.json"))
U = d["U"]; T = d["T"]; m = d["m"]; tabs = {int(k): v for k, v in d["tabs"].items()}
assert U % 7 == 0
c = -(-BN * U // BD)                      # ceil(BN*U/BD)
assert min(tabs[8][0]) >= c, (min(tabs[8][0]), c)
L = lambda xs: "[" + ", ".join(str(v) for v in xs) + "]"
out_lines = []; w = out_lines.append
w("import Mathlib\nopen Finset\n")
w(f"""/-! Card 5cfe17ebbb6e, statement `reward` (proposal d21f3207be7b) with the constant raised to {BN}/{BD}.
Step-function certificate on cells of width 1/{H}: `cell x = min ⌊{H} x + {m}⌋₊ {T}`. Tables in units of 1/{U},
produced by gen2.py; the finite checks are list checkers evaluated by the kernel (`decide +kernel`). -/
""")
w("namespace SP281R\n")
w(open("lean/generic.lean.part").read())
for k in range(8, 14):
    F, Ap, An, B = tabs[k]
    for nm, t in (("F", F), ("Ap", Ap), ("An", An), ("B", B)):
        w(f"def {nm}{k} : List ℕ := {L(t)}")
    w("")
w(f"def L13 : List ℕ := (List.range ({T} + 1)).map (fun j => if j = {T} then {4 * U // 7} else 0)")
w(f"def E13 (i : ℕ) : ℕ := if {m} ≤ i then {3 * U // 7} else 0\n")
for k in range(8, 14):
    G = "L13" if k == 13 else f"F{k+1}"
    E = "E13" if k == 13 else "(fun _ => 0)"
    w(f"theorem len{k} : F{k}.length = {T} + 1 ∧ Ap{k}.length = {T} + 1 ∧ An{k}.length = {T} + 1 ∧ B{k}.length = {T} + 1 ∧ {G}.length = {T} + 1 := by decide +kernel")
    nq = -(-(T + 1) // CH)
    for q in range(nq):
        w(f"theorem all{k}_{q} : allOK {H} {T} {E} ({q} * {CH}) ((Ap{k}.drop ({q} * {CH})).take {CH}) ((An{k}.drop ({q} * {CH})).take {CH}) ((B{k}.drop ({q} * {CH})).take {CH}) ({G}.drop ({q} * {CH})) = true := by decide +kernel")
    w(f"theorem all{k} : ∀ q, q < {nq} → allOK {H} {T} {E} (q * {CH}) ((Ap{k}.drop (q * {CH})).take {CH}) ((An{k}.drop (q * {CH})).take {CH}) ((B{k}.drop (q * {CH})).take {CH}) ({G}.drop (q * {CH})) = true")
    for q in range(nq):
        w(f"  | {q}, _ => all{k}_{q}")
    w(f"  | n + {nq}, h => absurd h (by omega)")
    w(f"theorem rel{k} : relOK {H} {k} 0 F{k} Ap{k} An{k} B{k} = true := by decide +kernel")
    w(f"theorem top{k} : B{k}.getD {T} 0 = 0 := by decide +kernel\n")
w(f"theorem low8 : F8.all (fun f => Nat.ble {c} f) = true := by decide +kernel\n")
w(f"""theorem L13_getD (j : ℕ) (hj : j ≤ {T}) : L13.getD j 0 = if j = {T} then {4 * U // 7} else 0 := by
  unfold L13
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem reward_strong {{ι : Type}} [Fintype ι] (w : ι → ℝ) (x : ℕ → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ k, 8 ≤ k → k ≤ 13 → ∀ i, -1/32 ≤ x k i)
    (hy : ∀ k, 8 ≤ k → k ≤ 13 → ∀ i, x k i ≤ x (k+1) i ∧ x (k+1) i ≤ x k i + 1)
    (hd : ∀ k, 8 ≤ k → k ≤ 13 → ∀ l : ℝ → ℝ, (∀ u, 0 ≤ l u) →
      0 ≤ ∑ i, w i * l (x k i) * (x (k+1) i - x k i -
         ((k:ℝ)-2*(x k i+1/32))/(64-k))) :
    ({BN}:ℝ)/{BD} ≤ ∑ i, w i * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) +
      (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by
  have hH : ({H}:ℕ) = 32 * {m} := by norm_num
  have hT : ({T}:ℕ) = {H} + {m} := by norm_num
  have hm : 0 < ({m}:ℕ) := by norm_num""")
for k in range(8, 14):
    G = "L13" if k == 13 else f"F{k+1}"
    E = "E13" if k == 13 else "(fun _ => 0)"
    nq = -(-(T + 1) // CH)
    w(f"""  have s{k} := stage_of_chunks hH hT hm {k} (by norm_num) (by norm_num) {E} F{k} Ap{k} An{k} B{k} {G}
    len{k} {CH} {nq} (by norm_num) (by norm_num) all{k} rel{k} top{k} w x hw (hx {k} (by norm_num) (by norm_num))
    (hy {k} (by norm_num) (by norm_num)) (hd {k} (by norm_num) (by norm_num))""")
    if k < 13:
        w(f"  simp only [zero_add] at s{k}")
w(f"""  have hlow : ({c}:ℝ) ≤ ∑ i, w i * (F8.getD (cell {H} {m} {T} (x 8 i)) 0 : ℝ) := by
    have h1 : ∀ i, w i * ({c}:ℝ) ≤ w i * (F8.getD (cell {H} {m} {T} (x 8 i)) 0 : ℝ) := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hc := cell_le (H := {H}) (m := {m}) (T := {T}) (x 8 i)
      have hmem : F8.getD (cell {H} {m} {T} (x 8 i)) 0 ∈ F8 := by
        rw [List.getD_eq_getElem _ _ (by rw [len8.1]; omega)]
        exact List.getElem_mem _
      have h2 := (List.all_eq_true.mp low8) _ hmem
      have h3 : {c} ≤ F8.getD (cell {H} {m} {T} (x 8 i)) 0 := Nat.le_of_ble_eq_true h2
      exact_mod_cast h3
    calc ({c}:ℝ) = ∑ i, w i * ({c}:ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * (F8.getD (cell {H} {m} {T} (x 8 i)) 0 : ℝ) := Finset.sum_le_sum (fun i _ => h1 i)
  have hfin : ∑ i, w i * ((E13 (cell {H} {m} {T} (x 13 i)) + L13.getD (cell {H} {m} {T} (x 14 i)) 0 : ℕ) : ℝ)
      = {U} * ∑ i, w i * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) + (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hc14 := cell_le (H := {H}) (m := {m}) (T := {T}) (x 14 i)
    rw [L13_getD _ hc14]
    have e : ((E13 (cell {H} {m} {T} (x 13 i)) + (if cell {H} {m} {T} (x 14 i) = {T} then {4 * U // 7} else 0) : ℕ) : ℝ)
        = {U} * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) + (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by
      unfold E13
      by_cases h1 : 0 ≤ x 13 i <;> by_cases h2 : 1 ≤ x 14 i
      · rw [if_pos ((cell_pos hH hT hm _).mpr h1), if_pos ((cell_top hH hT hm _).mpr h2), if_pos h1, if_pos h2]
        norm_num
      · rw [if_pos ((cell_pos hH hT hm _).mpr h1), if_neg (fun h => h2 ((cell_top hH hT hm _).mp h)), if_pos h1,
          if_neg h2]
        norm_num
      · rw [if_neg (fun h => h1 ((cell_pos hH hT hm _).mp h)), if_pos ((cell_top hH hT hm _).mpr h2), if_neg h1,
          if_pos h2]
        norm_num
      · rw [if_neg (fun h => h1 ((cell_pos hH hT hm _).mp h)), if_neg (fun h => h2 ((cell_top hH hT hm _).mp h)),
          if_neg h1, if_neg h2]
        norm_num
    rw [e]
    ring
  rw [hfin] at s13
  have hfrac : ({BN}:ℝ)/{BD} * {U} ≤ {c} := by norm_num
  have hU : (0:ℝ) < {U} := by norm_num
  have hchain : ({BN}:ℝ)/{BD} * {U} ≤ {U} * ∑ i, w i * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) +
      (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by linarith
  nlinarith

/-- The author's statement, verbatim. -/
theorem reward {{ι : Type}} [Fintype ι] (w : ι → ℝ) (x : ℕ → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ k, 8 ≤ k → k ≤ 13 → ∀ i, -1/32 ≤ x k i)
    (hy : ∀ k, 8 ≤ k → k ≤ 13 → ∀ i, x k i ≤ x (k+1) i ∧ x (k+1) i ≤ x k i + 1)
    (hd : ∀ k, 8 ≤ k → k ≤ 13 → ∀ l : ℝ → ℝ, (∀ u, 0 ≤ l u) →
      0 ≤ ∑ i, w i * l (x k i) * (x (k+1) i - x k i -
         ((k:ℝ)-2*(x k i+1/32))/(64-k))) :
    0.363 ≤ ∑ i, w i * ((if 0 ≤ x 13 i then (3:ℝ)/7 else 0) +
      (if 1 ≤ x 14 i then (4:ℝ)/7 else 0)) := by
  have := reward_strong w x hw hw1 hx hy hd
  norm_num at this ⊢
  linarith

end SP281R

#print axioms SP281R.reward_strong
#print axioms SP281R.reward""")
open(out, "w").write("\n".join(out_lines) + "\n")
print("wrote", out, "c =", c)
