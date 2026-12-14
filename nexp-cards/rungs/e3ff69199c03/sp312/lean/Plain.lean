import SP312.Correct

/-!
# The Fin-indexed formula and its input word, in own definitions (no outside file is imported)

`phiP C r h` is the formula of a regular circuit with literals in `Fin (r + C.size) × Bool`. `slotF`,
`encClausesF`, `encInputF`, `binaryF` restate, in this project's own words, the input and output words that
the counting theorem's statement describes (clause fields of `log2 (2 n) + 1` bits holding slot numbers, the
count in `n + 1` bits). `encInputF_phiP`: the writer `Tf` produces exactly `encInputF 3 (phiP C r h)`.
-/

namespace SP312

open PEqualNP.CircuitLowerBounds SP311 SP271

/-- A clause list with variables below `N`, as a formula of the counting theorem. -/
def toFin (N : ℕ) (ψ : List Clause) (hb : ∀ cl ∈ ψ, ∀ l ∈ cl, l.1 < N) : List (List (Fin N × Bool)) :=
  ψ.attach.map fun cl => cl.1.attach.map fun l => (⟨l.1.1, hb cl.1 cl.2 l.1 l.2⟩, l.1.2)

theorem toFin_back (N : ℕ) (ψ : List Clause) (hb : ∀ cl ∈ ψ, ∀ l ∈ cl, l.1 < N) :
    (toFin N ψ hb).map (fun cl => cl.map fun l => (l.1.val, l.2)) = ψ := by
  unfold toFin
  rw [List.map_map]
  have : ∀ cl : {cl // cl ∈ ψ},
      ((fun cl : List (Fin N × Bool) => cl.map fun l => (l.1.val, l.2)) ∘
        fun cl : {cl // cl ∈ ψ} => cl.1.attach.map fun l => ((⟨l.1.1, hb cl.1 cl.2 l.1 l.2⟩ : Fin N), l.1.2)) cl
        = cl.1 := by
    intro cl
    simp only [Function.comp, List.map_map]
    have h2 : ((fun l : Fin N × Bool => (l.1.val, l.2)) ∘
        fun l : {l // l ∈ cl.1} => ((⟨l.1.1, hb cl.1 cl.2 l.1 l.2⟩ : Fin N), l.1.2)) = Subtype.val := by
      funext l; rfl
    rw [h2, List.attach_map_subtype_val]
  rw [List.map_congr_left (fun cl _ => this cl), List.attach_map_subtype_val]

theorem toFin_facts (N : ℕ) (ψ : List Clause) (hb : ∀ cl ∈ ψ, ∀ l ∈ cl, l.1 < N) :
    (toFin N ψ hb).length = ψ.length ∧ (ψ.Nodup → (toFin N ψ hb).Nodup) ∧
    (∀ k, (∀ cl ∈ ψ, cl.length ≤ k) → ∀ cl ∈ toFin N ψ hb, cl.length ≤ k) ∧
    ((∀ v < N, ∃ cl ∈ ψ, ∃ l ∈ cl, l.1 = v) → (∀ i : Fin N, ∃ C ∈ toFin N ψ hb, ∃ l ∈ C, l.1 = i)) ∧
    ∀ a : Fin N → Bool, (∀ C ∈ toFin N ψ hb, ∃ l ∈ C, a l.1 = l.2) ↔ SatN (ext a) ψ := by
  have hback := toFin_back N ψ hb
  refine ⟨by simp [toFin], ?_, ?_, ?_, ?_⟩
  · intro hnd
    rw [← hback] at hnd
    exact List.Nodup.of_map _ hnd
  · intro k hk cl hcl
    obtain ⟨cl0, -, rfl⟩ := List.mem_map.mp hcl
    simpa using hk cl0.1 cl0.2
  · intro hocc i
    obtain ⟨cl, hcl, l, hl, hlv⟩ := hocc i.val i.isLt
    refine ⟨_, List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩,
      (⟨l.1, hb cl hcl l hl⟩, l.2), List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    exact Fin.ext hlv
  · intro a
    unfold SatN
    constructor
    · intro h cl hcl
      obtain ⟨l', hl', he⟩ := h _ (List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩)
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl'
      refine ⟨l.1, l.2, ?_⟩
      have hlt := hb cl hcl l.1 l.2
      simpa [ext, hlt] using he
    · intro h C hC
      obtain ⟨cl, -, rfl⟩ := List.mem_map.mp hC
      obtain ⟨l, hl, he⟩ := h cl.1 cl.2
      have hlt := hb cl.1 cl.2 l hl
      refine ⟨(⟨l.1, hlt⟩, l.2), List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      simpa [ext, hlt] using he


/-- The formula of a regular circuit with literals in `Fin (r + C.size) × Bool`. -/
def phiP (C : Circuit) (r : ℕ) (h : Reg C r) : List (List (Fin (r + C.size) × Bool)) :=
  toFin (r + C.size) (psi C r) (fun cl hcl l hl => ((psi_facts C r h).2.2.1 cl hcl).2 l hl)

/-- Length `4 g + 1`; clauses of at most three literals, none repeated; every variable occurs; the number of
satisfying assignments is the number of accepting inputs. -/
theorem phiP_facts (C : Circuit) (r : ℕ) (h : Reg C r) :
    (phiP C r h).length = 4 * C.size + 1 ∧
    ((∀ cl ∈ phiP C r h, cl.length ≤ 3) ∧ (phiP C r h).Nodup) ∧
    (∀ i : Fin (r + C.size), ∃ cl ∈ phiP C r h, ∃ l ∈ cl, l.1 = i) ∧
    (Finset.univ.filter fun a : Fin (r + C.size) → Bool => ∀ cl ∈ phiP C r h, ∃ l ∈ cl, a l.1 = l.2).card =
      Fintype.card {x : Fin r → Bool // C.eval (List.ofFn x) = true} := by
  classical
  obtain ⟨p1, p2, p3, p4⟩ := psi_facts C r h
  obtain ⟨t1, t2, t3, t4, t5⟩ := toFin_facts (r + C.size) (psi C r)
    (fun cl hcl l hl => (p3 cl hcl).2 l hl)
  refine ⟨by unfold phiP; rw [t1, p1], ⟨t3 3 (fun cl hcl => (p3 cl hcl).1), t2 p2⟩, t4 p4, ?_⟩
  rw [← card_sem C r, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun a => (t5 a).trans (sat_psi C r h.2.2 a)))

/-! ### The words -/

/-- The slot number of a position of a clause. -/
def slotF {n : ℕ} : Option (Fin n × Bool) → ℕ
  | none => 0
  | some l => 2 * l.1.val + 1 + l.2.toNat

/-- `1^n 0`, then per clause `k` fields of `log2 (2 n) + 1` bits. -/
def encClausesF (k : ℕ) {n : ℕ} (φ : List (List (Fin n × Bool))) : List Bool :=
  List.replicate n true ++ false :: φ.flatMap fun C => (List.range k).flatMap fun j =>
    (List.range (Nat.log2 (2 * n) + 1)).map (slotF C[j]?).testBit

/-- `1^k 0`, then `encClausesF k φ`. -/
def encInputF (k : ℕ) {n : ℕ} (φ : List (List (Fin n × Bool))) : List Bool :=
  List.replicate k true ++ false :: encClausesF k φ

/-- The lowest `n + 1` bits of `c`, lowest first. -/
def binaryF (n c : ℕ) : List Bool := (List.range (n + 1)).map c.testBit

theorem slot_map {n : ℕ} (C : List (Fin n × Bool)) (j : ℕ) :
    slotN (C.map fun l => (l.1.val, l.2))[j]? = slotF C[j]? := by
  rw [List.getElem?_map]
  cases C[j]? <;> rfl

theorem encN_map {n : ℕ} (k W : ℕ) (φ : List (List (Fin n × Bool))) :
    encN k W (φ.map fun cl => cl.map fun l => (l.1.val, l.2)) =
      φ.flatMap fun C => (List.range k).flatMap fun j => (List.range W).map (slotF C[j]?).testBit := by
  unfold encN
  rw [List.flatMap_map]
  refine List.flatMap_congr fun C _ => ?_
  refine List.flatMap_congr fun j _ => ?_
  show bitsW W (slotN (C.map fun l => (l.1.val, l.2))[j]?) = _
  rw [slot_map]
  rfl

/-- **The writer produces the input word of the formula.** -/
theorem encInputF_phiP (C : Circuit) (r : ℕ) (h : Reg C r) (hN : 1 ≤ r + C.size) :
    Tf (encC C r) = encInputF 3 (phiP C r h) := by
  rw [Tf_encC C r h hN]
  unfold encInputF encClausesF phiP
  rw [← encN_map, toFin_back]
  simp [List.replicate]

end SP312

#print axioms SP312.phiP_facts
#print axioms SP312.encInputF_phiP
