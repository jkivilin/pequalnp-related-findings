import SP312.Normal

/-!
# Unused inputs: every circuit on `r ≥ 1` inputs as a circuit in which every input is read

`reduce_inputs`: one more gate, `r'` inputs with `1 ≤ r' ≤ r`, every input read, and
`count C = 2^(r - r') * count C'`. With `normal_form`: every circuit of fan-in at most two has a regular
circuit with three more gates and that count relation (`regular_form`).
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311

/-- `C` with one more gate at the end that reads input 0 and, if the output wire is an input, that input. -/
def addDummy (C : Circuit) (r : ℕ) : Circuit :=
  ⟨C.gates ++ [⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩],
    if C.output < r + C.size then C.output else r + C.size + 1⟩

theorem addDummy_eval (C : Circuit) (x : List Bool) :
    (addDummy C x.length).eval x = C.eval x := by
  have hlen : (C.gates.foldl wstep x).length = x.length + C.size := by rw [foldl_length]; rfl
  have hw : (addDummy C x.length).wires x = C.wires x ++
      [GateOp.or.eval ([0, if C.output < x.length then C.output else 0].map fun i => (C.wires x).getD i false)] := by
    show (C.gates ++ [_]).foldl wstep x = _
    rw [List.foldl_append]
    rfl
  unfold Circuit.eval
  rw [hw]
  show (C.wires x ++ _).getD (if C.output < x.length + C.size then C.output else x.length + C.size + 1) false = _
  have hl : (C.wires x).length = x.length + C.size := hlen
  by_cases h : C.output < x.length + C.size
  · rw [if_pos h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact h)]
  · rw [if_neg h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [List.length_append, hl]; simp),
      List.getElem?_eq_none (by rw [hl]; omega)]

/-- A gate list with every wire index sent through `μ`. -/
def renG (μ : ℕ → ℕ) (gs : List Gate) : List Gate := gs.map fun g => ⟨g.op, g.inputs.map μ⟩

theorem ren_wires (μ : ℕ → ℕ) (x x' : List Bool) : ∀ (gs : List Gate) (v : List Bool),
    (∀ g ∈ gs, ∀ i ∈ g.inputs, ∀ u : List Bool, u.length = v.length ∨ v.length ≤ u.length →
      (x' ++ u).getD (μ i) false = (x ++ u).getD i false) →
    ∃ V : List Bool, v.length ≤ V.length ∧ gs.foldl wstep (x ++ v) = x ++ V ∧
      (renG μ gs).foldl wstep (x' ++ v) = x' ++ V := by
  intro gs
  induction gs with
  | nil => intro v _; exact ⟨v, le_rfl, rfl, rfl⟩
  | cons g gs ih =>
    intro v h
    have hval : (g.inputs.map μ).map (fun i => (x' ++ v).getD i false) =
        g.inputs.map (fun i => (x ++ v).getD i false) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => h g (List.mem_cons_self ..) i hi v (Or.inl rfl)
    obtain ⟨V, hV, h1, h2⟩ := ih (v ++ [g.op.eval (g.inputs.map fun i => (x ++ v).getD i false)])
      (fun g' hg' i hi u hu => h g' (List.mem_cons_of_mem _ hg') i hi u (Or.inr (by
        rcases hu with hu | hu <;> simp at hu <;> omega)))
    refine ⟨V, by simp at hV; omega, ?_, ?_⟩
    · rw [List.foldl_cons, ← h1]
      congr 1
      simp [wstep]
    · show (⟨g.op, g.inputs.map μ⟩ :: renG μ gs).foldl wstep (x' ++ v) = _
      rw [List.foldl_cons, ← h2]
      congr 1
      unfold wstep
      simp only [hval]
      simp

section renumber

open Classical

variable (D : Circuit) (r : ℕ)

/-- The inputs that some gate reads. -/
noncomputable def readSet : Finset (Fin r) := Finset.univ.filter fun v => ∃ g ∈ D.gates, v.val ∈ g.inputs

/-- The new index of a wire: read inputs are renumbered, gate wires move by `r' - r`. -/
noncomputable def muR (i : ℕ) : ℕ :=
  if h : i < r then
    (if hu : (⟨i, h⟩ : Fin r) ∈ readSet D r then ((readSet D r).equivFin ⟨⟨i, h⟩, hu⟩).val else 0)
  else i - r + (readSet D r).card

/-- The circuit on the read inputs only. -/
noncomputable def renC : Circuit := ⟨renG (muR D r) D.gates, muR D r D.output⟩

/-- The restriction of an input to the read inputs. -/
noncomputable def restr (x : Fin r → Bool) : Fin (readSet D r).card → Bool :=
  fun j => x ((readSet D r).equivFin.symm j).1

theorem getD_ren (x : Fin r → Bool) (u : List Bool) (i : ℕ) (hi : ∀ h : i < r, (⟨i, h⟩ : Fin r) ∈ readSet D r) :
    (List.ofFn (restr D r x) ++ u).getD (muR D r i) false = (List.ofFn x ++ u).getD i false := by
  unfold muR
  by_cases h : i < r
  · rw [dif_pos h, dif_pos (hi h)]
    have h1 : ((readSet D r).equivFin ⟨⟨i, h⟩, hi h⟩).val < (List.ofFn (restr D r x)).length := by simp
    have h2 : i < (List.ofFn x).length := by simpa using h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_ofFn, Option.getD_some]
    simp [restr]
  · rw [dif_neg h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega)]
    congr 2
    simp <;> omega

theorem renC_eval (hout : ∀ h : D.output < r, (⟨D.output, h⟩ : Fin r) ∈ readSet D r) (x : Fin r → Bool) :
    (renC D r).eval (List.ofFn (restr D r x)) = D.eval (List.ofFn x) := by
  obtain ⟨V, -, h1, h2⟩ := ren_wires (muR D r) (List.ofFn x) (List.ofFn (restr D r x)) D.gates []
    (fun g hg i hi u _ => getD_ren D r x u i (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hi⟩))
  rw [List.append_nil] at h1 h2
  unfold Circuit.eval
  show ((renG (muR D r) D.gates).foldl wstep (List.ofFn (restr D r x))).getD (muR D r D.output) false =
    (D.gates.foldl wstep (List.ofFn x)).getD D.output false
  rw [h1, h2]
  exact getD_ren D r x V D.output hout

theorem renC_reads : ∀ v < (readSet D r).card, ∃ g ∈ (renC D r).gates, v ∈ g.inputs := by
  intro v hv
  obtain ⟨g, hg, hmem⟩ := (Finset.mem_filter.mp ((readSet D r).equivFin.symm ⟨v, hv⟩).2).2
  refine ⟨⟨g.op, g.inputs.map (muR D r)⟩, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
  refine List.mem_map.mpr ⟨_, hmem, ?_⟩
  have hlt := ((readSet D r).equivFin.symm ⟨v, hv⟩).1.isLt
  unfold muR
  rw [dif_pos hlt, dif_pos ((readSet D r).equivFin.symm ⟨v, hv⟩).2]
  simp

theorem renC_count (hout : ∀ h : D.output < r, (⟨D.output, h⟩ : Fin r) ∈ readSet D r) :
    Fintype.card {x : Fin r → Bool // D.eval (List.ofFn x) = true} =
      2 ^ (r - (readSet D r).card) *
        Fintype.card {x' : Fin (readSet D r).card → Bool // (renC D r).eval (List.ofFn x') = true} := by
  let U := readSet D r
  let E : (Fin r → Bool) ≃ (Fin U.card → Bool) × ({v : Fin r // ¬ v ∈ U} → Bool) :=
    (Equiv.piEquivPiSubtypeProd (fun v : Fin r => v ∈ U) (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.arrowCongr U.equivFin (Equiv.refl Bool)) (Equiv.refl _))
  have hE : ∀ x : Fin r → Bool, (E x).1 = restr D r x := by
    intro x
    funext j
    simp [E, Equiv.arrowCongr, restr, U]
  have h1 : Fintype.card {x : Fin r → Bool // D.eval (List.ofFn x) = true} =
      Fintype.card {p : (Fin U.card → Bool) × ({v : Fin r // ¬ v ∈ U} → Bool) //
        (renC D r).eval (List.ofFn p.1) = true} :=
    Fintype.card_congr (E.subtypeEquiv (fun x => by rw [hE, renC_eval D r hout]))
  have h2 : Fintype.card {p : (Fin U.card → Bool) × ({v : Fin r // ¬ v ∈ U} → Bool) //
        (renC D r).eval (List.ofFn p.1) = true} =
      Fintype.card ({b : Fin U.card → Bool // (renC D r).eval (List.ofFn b) = true} ×
        ({v : Fin r // ¬ v ∈ U} → Bool)) :=
    Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun b : Fin U.card → Bool => (renC D r).eval (List.ofFn b) = true))
  have h3 : Fintype.card ({v : Fin r // ¬ v ∈ U} → Bool) = 2 ^ (r - U.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
    congr 2
    simp
  rw [h1, h2, Fintype.card_prod, h3, Nat.mul_comm]

end renumber

/-- **Unused inputs.** -/
theorem reduce_inputs (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ r ∧ (∀ g ∈ C'.gates, g.inputs.length ≤ 2) ∧
      C'.size = C.size + 1 ∧ (∀ v < r', ∃ g ∈ C'.gates, v ∈ g.inputs) ∧
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} =
        2 ^ (r - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} := by
  classical
  let D := addDummy C r
  have hdummy : (⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩ : Gate) ∈ D.gates := by
    show _ ∈ C.gates ++ [_]
    simp
  have h0 : (⟨0, by omega⟩ : Fin r) ∈ readSet D r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hdummy, by simp⟩
  have hout : ∀ h : D.output < r, (⟨D.output, h⟩ : Fin r) ∈ readSet D r := by
    intro h
    have hD : D.output = if C.output < r + C.size then C.output else r + C.size + 1 := rfl
    have hlt : C.output < r := by
      rw [hD] at h
      split_ifs at h with h'
      · exact h
      · omega
    have hDo : D.output = C.output := by rw [hD, if_pos (by omega)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hdummy, ?_⟩
    simp [hDo, hlt]
  have hcount := renC_count D r hout
  have hevalD : ∀ x : Fin r → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn x) := by
    intro x
    have := addDummy_eval C (List.ofFn x)
    rw [List.length_ofFn] at this
    exact this
  refine ⟨(readSet D r).card, renC D r, ?_, ?_, ?_, ?_, renC_reads D r, ?_⟩
  · exact Finset.card_pos.mpr ⟨_, h0⟩
  · calc (readSet D r).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := by simp
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    rw [List.length_map]
    have : g0 ∈ C.gates ++ [⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩] := hg0
    rcases List.mem_append.mp this with h | h
    · exact hC g0 h
    · have : g0 = ⟨GateOp.or, [0, if C.output < r then C.output else 0]⟩ := by simpa using h
      rw [this]; simp
  · show (renG (muR D r) D.gates).length = C.gates.length + 1
    simp [renG, D, addDummy]
  · rw [← hcount]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [hevalD x]))

/-- **Every circuit of fan-in at most two has a regular form.** On `r ≥ 1` inputs: a regular circuit `C'` on
`r'` inputs, `1 ≤ r' ≤ r`, with three more gates and `count C = 2^(r - r') * count C'`. -/
theorem regular_form (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (r' : ℕ) (C' : Circuit), 1 ≤ r' ∧ r' ≤ r ∧ Reg C' r' ∧ C'.size = C.size + 3 ∧
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} =
        2 ^ (r - r') * Fintype.card {x' : Fin r' → Bool // C'.eval (List.ofFn x') = true} := by
  obtain ⟨r', C1, h1, h2, h3, h4, h5, h6⟩ := reduce_inputs C hC r hr
  obtain ⟨n1, n2, -, n4⟩ := normal_form C1 h3 r' h1 h5
  exact ⟨r', norm C1 r', h1, h2, n1, by rw [n2, h4], by rw [h6, n4]⟩

end SP312

#print axioms SP312.regular_form
