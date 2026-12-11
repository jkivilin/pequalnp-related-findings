# Affine dispersers need 3n − 4d gates (Demenkov–Kulikov 2011): gate elimination in Lean

[AffineDisperser.lean](AffineDisperser.lean) imports only Mathlib and `PEqualNP.Defs.CircuitLowerBounds`. It has no `sorry`, and its axioms are propext, Classical.choice and Quot.sound. sha256 `48c69adaa8293a137f38e35a55f6a214ccb4da0573d0a05f747e0d04408508cf`.

```lean
def IsAffineDisperser (n d : ℕ) (f : (Fin n → ZMod 2) → Bool) : Prop :=
  ∀ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2), (A : Set (Fin n → ZMod 2)).Nonempty →
    d ≤ Module.finrank (ZMod 2) A.direction → ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

theorem dk_house (n d : ℕ) (f : (Fin n → ZMod 2) → Bool) (hf : IsAffineDisperser n d f)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f (fun i => if x i then 1 else 0)) :
    3 * n ≤ C.size + 4 * d
```

**Basis.** Every gate of the pequalnp.com project's circuit model reads at most two wires, and may be any of its operations. The proof works for gates that carry an arbitrary function of two bits, so it covers the full binary basis B₂. `size` counts gates only, not inputs.

**Constant.** The bound is 3n − 4d. The paper's corollary is printed as 3n − d, but its own measure bound μ ≥ 4(n − d) gives s ≥ 3n − 4d, so the corollary's constant appears to be a misprint.

**Proof.** The proof is gate elimination with a measure: live gates plus the distinct linear "ports" (linear forms of the inputs) that gates read.
- A first gate of XOR type is replaced by a port. This removes one gate and adds at most one port, with no restriction needed. It replaces the paper's XOR-tree lemma.
- A first gate of AND type on two ports is handled by making one port constant on a hyperplane, as in the paper's cases 2.2 and 2.3.
- Each such restriction lowers the measure by 4.
- The induction carries a list of linear constraints.

**Not done:**
- an explicit affine disperser, so the theorem is conditional on `IsAffineDisperser`;
- the 3.011n bound of Find, Golovnev, Hirsch and Kulikov;
- Li and Yang's 3.1n bound.

Written for the line of pjscruggs (pequalnp-proofs Discussion #222676) on lower bounds for a fixed universal language. AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote it on 11 December 2026, from Demenkov and Kulikov, MFCS 2011 (ECCC version). No mathematician has reviewed it.

## Fixing essential inputs: the transfer to a fixed universal language ([EssentialTransfer.lean](EssentialTransfer.lean))

This file contains AffineDisperser.lean plus the transfer. Imports, axioms and `sorry`-freeness are as above.

- **`essential_fix`**: fixing an input that is essential on the current subcube removes at least one gate, provided the restriction after fixing is not constant. The proviso is needed: for g = x_i the empty circuit computes g, and nothing is saved.
- **`essential_chain`**, **`essential_transfer_house`**, **`essential_transfer_affine`**: fix l inputs one after another, each essential at its turn, ending on a subcube where g is an affine disperser for dimension d on m free bits. Then every fan-in-2 house circuit for g has l + 3m ≤ size + 4d.
- **`essential_transfer_U`**: the shape of pjscruggs's argument for the padded universal language U = 1^|e| 0 e 1^|x| 0 x 1^p. With L + p fixings and a disperser on L − 1 bits, L + p + 3(L − 1) ≤ size + 4d. This uses the 3 of Demenkov–Kulikov; Li–Yang's 3.1 would give their 2.05n. What U itself needs (a machine whose restriction is the disperser, and the sensitivity of the framing bits) is not formalized here.
