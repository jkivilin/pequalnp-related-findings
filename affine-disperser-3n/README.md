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

**Basis.** The exported theorems are about the project's circuit model, restricted to fan-in ≤ 2. Its gate operations are AND, OR, NOT, MOD_m and MAJ. The internal measure lemma (`port_bound` / `port_bound1`) is proved for gates computing an arbitrary function of two bits. The B₂ corollary is exported in [ExplicitDisperser3nB2.lean](ExplicitDisperser3nB2.lean) (below). `size` counts gates only, not inputs.

**Constant.** The bound is 3n − 4d. The paper's corollary is printed as 3n − d, but its own measure bound μ ≥ 4(n − d) gives s ≥ 3n − 4d, so the corollary's constant appears to be a misprint.

**Proof.** The proof is gate elimination with a measure: live gates plus the distinct linear "ports" (linear forms of the inputs) that gates read.
- A first gate of XOR type is replaced by a port. This removes one gate and adds at most one port, with no restriction needed. It replaces the paper's XOR-tree lemma.
- A first gate of AND type on two ports is handled by making one port constant on a hyperplane, as in the paper's cases 2.2 and 2.3.
- Each such restriction lowers the measure by 4.
- The induction carries a list of linear constraints.

**Not done:**
- the 3.011n bound of Find, Golovnev, Hirsch and Kulikov;
- Li and Yang's 3.1n bound.

Written for the line of pjscruggs (pequalnp-proofs Discussion #222676) on lower bounds for a fixed universal language. AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote it on 11 December 2026, from Demenkov and Kulikov, MFCS 2011 (ECCC version). No mathematician has reviewed it.

## Fixing essential inputs: the transfer to a fixed universal language ([EssentialTransfer.lean](EssentialTransfer.lean))

This file contains AffineDisperser.lean plus the transfer. Imports, axioms and `sorry`-freeness are as above.

- **`essential_fix`**: fixing an input that is essential on the current subcube removes at least one gate, provided the restriction after fixing is not constant. The proviso is needed: for g = x_i the empty circuit computes g, and nothing is saved.
- **`essential_chain`**, **`essential_transfer_house`**, **`essential_transfer_affine`**: fix l inputs one after another, each essential at its turn, ending on a subcube where g is an affine disperser for dimension d on m free bits. Then every fan-in-2 house circuit for g has l + 3m ≤ size + 4d.
- **`essential_transfer_U`**: the shape of pjscruggs's argument for the padded universal language U = 1^|e| 0 e 1^|x| 0 x 1^p. With L + p fixings and a disperser on L − 1 bits, L + p + 3(L − 1) ≤ size + 4d. This uses the 3 of Demenkov–Kulikov; Li–Yang's 3.1 would give their 2.05n. What U itself needs (a machine whose restriction is the disperser, and the sensitivity of the framing bits) is not formalized here.

## Unconditional: an explicit family needs 3n − o(n) gates

[ExplicitDisperser3n.lean](ExplicitDisperser3n.lean) is self-contained: it contains the file above, followed by the disperser. It imports only Mathlib and `PEqualNP.Defs.CircuitLowerBounds`. It has no `sorry`, `native_decide` or `axiom`, and its axioms are propext, Classical.choice and Quot.sound. sha256 `0206bf6c28982b74c7c063f50f2dd861716e70afb5a901fc637d95626d35d5d2`.

```lean
theorem Fam_disperser (n : ℕ) (hn : 1 ≤ n) : SP91.IsAffineDisperser n (dOf n hn) (Fam n hn)

theorem Fam_gate_bound (n : ℕ) (hn : 1 ≤ n) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (h2 : ∀ gt ∈ C.gates, gt.inputs.length ≤ 2)
    (hC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = Fam n hn (fun i => if x i then 1 else 0)) :
    3 * n ≤ C.size + 4 * dOf n hn ∧ dOf n hn ≤ 1063 * sOf n ^ 4 ∧ sOf n ^ 5 ≤ n
```

So every fan-in-≤2 circuit of the project's model computing `Fam n` has at least 3n − 4252·n^(4/5) gates. **The bound is positive only for n above about 5.7·10^15.** This is an asymptotic statement; the constants were not optimized.

**The family** is the Ben-Sasson–Kopparty block construction (ECCC TR10-044, Theorem 7.3), with other parameters; the exponent 4/5 is theirs.
- **Parameters:** s = ⌊n^(1/5)⌋; k = the least prime in (s³, 2s³] (Bertrand); r = ⌊n/k⌋, g = s², t = ⌊(k−1)/g⌋ + 1.
- **Input:** the first r·k bits are read as x_0, …, x_(r−1) in GF(2^k) through a basis.
- **Output:** Fam n = [φ(Σ_{|J|=t} Π_{l∈J} x_l^(2^(l+1)−1)) = 1], where φ is a nonzero functional.

**The field-level theorem** (`field_disperser`): for any field K with [K:F₂] = k prime and t·g ≥ k − 1, the function above is not constant on any affine F₂-subspace of K^r of dimension greater than (t−1)·k + Σ_{l<r}(l+g).

**The proof is not the paper's.** It uses no subspace polynomials and no permanents. Instead:
- finite differences over F₂;
- the full (2^w − 1)-power difference is nonzero, by an interpolation argument;
- a linear Cauchy–Davenport theorem in prime degree, dim(AB) ≥ min(k, dim A + dim B − 1);
- Bourgain's decomposition as a dimension inequality;
- a weight lemma that isolates one term of the symmetric polynomial.

**Explicitness.** `Fam` uses `GaloisField 2 k` with a basis chosen by `Module.finBasis`. `bits_disperser` and `bits_gate_bound` hold for every field of 2^k elements, every coordinate isomorphism and every nonzero functional, so a concrete F₂[X]/(p) with its power basis can be substituted. The substitution is done in [ExplicitDisperser3nEval.lean](ExplicitDisperser3nEval.lean) (below); a proof that the family is in P is not.

## Related independent work

[nameonething/mcsp-circuit-bounds-lean](https://github.com/nameonething/mcsp-circuit-bounds-lean) (Apache-2.0, Lean 4.36, no Mathlib) proves `theorem_affine_disperser_3n`: 3n + 1 ≤ g + 4d for B₂ circuits. That is one gate stronger than `dk_house` here.
- **The circuit model and the disperser definitions are equivalent to ours**, for d ≤ n. Size counts gates only.
- **The +1 is a real improvement.** Their potential counts every input form, including one that only feeds the output, and the base case gives 1. Our measure counts only ports read by live gates.
- **They give no explicit disperser in Lean.** Their explicit 4.6177n bound for Xin Li's extractor is a written proof with a computed check.

An AI subagent of ours read that repository's code (it did not build it). The +1 below was then written from a prose description of their method, without the author of the port seeing their code. Their equivalence claims above come from that reading and were not independently checked.

## The +1: 3n + 1 ≤ size + 4d

[ExplicitDisperser3nPlus1.lean](ExplicitDisperser3nPlus1.lean) imports only Mathlib and `PEqualNP.Defs.CircuitLowerBounds`. It has no sorry and uses only the standard axioms. sha256 `131cfd0fa955e2f11beb0b41ceab4c6f8571973c40c2e4e6b77b540f69805d48`.

- `SP91.dk_house1`: 3n + 1 ≤ size + 4d, with the same hypotheses as `dk_house`.
- `SP92.Fam_gate_bound1`: the explicit family needs at least 3n + 1 − 4252·n^(4/5) gates.

**Method.** This follows the idea of the independent result above: the measure also counts a port that is only the circuit output, and a well-formed circuit of measure 0 is constant, which gives the base case. It was written from a description of the method, without reading that repository's code. The change is local, about 60 changed lines and 130 new ones.

## A concrete family, with no chosen basis

[ExplicitDisperser3nConcrete.lean](ExplicitDisperser3nConcrete.lean) imports only Mathlib and the Defs. It has no sorry and uses only the standard axioms. sha256 `620b0436e37ef96aa7eec29296c56f429369998a3a0325e3db919d739464e623`.

`FamC n` is the same construction over K = F₂[X]/(p), read in the power basis 1, x, …, x^(k−1), with φ = the constant coefficient. p is the least irreducible polynomial X^k + Σ m_i X^i of degree k = kOf n, ordered by m as a binary number. Every ingredient is determined, with no basis chosen by `Classical.choice`.

`SP92.FamC_gate_bound`: 3n + 1 ≤ size + 4·dOf n, with dOf n ≤ 1063·n^(4/5).

**Not shown: that FamC is in P.** Two things stand in the way.
- **The machines:** they would have to be built on the project's TM2 `P`. That is a project-sized job.
- **Finding p:** the search for the least irreducible polynomial has no known polynomial bound.

The disperser theorem holds for every irreducible p of degree k, so a polynomial-time version would instead use a deterministic polynomial-time construction of an irreducible polynomial over F₂, such as Shoup's (1990).

## Full binary basis B₂

[ExplicitDisperser3nB2.lean](ExplicitDisperser3nB2.lean) is the concrete file plus about 200 lines. It has no sorry and uses only the standard axioms. sha256 `c55f034f91bf21c06547fe2884cefb3f469183913b9bcf622d594da53b5c85a7`.
- **The model:** `SP91.BCircuit` is a plain circuit whose gates apply an arbitrary `op : Bool → Bool → Bool` to two wires. Its size is the number of gates. A read of a missing wire gives `false`, which only makes the model stronger.
- `SP91.dk_house1_B2`: 3n + 1 ≤ size + 4d for every B₂ circuit computing an affine disperser of dimension d.
- `SP92.FamC_gate_bound_B2`: the same bound for the concrete family, with dOf n ≤ 1063·sOf n⁴ and sOf n⁵ ≤ n. That is at least 3n + 1 − 4252·n^(4/5) gates; the n^(4/5) form itself is arithmetic, not stated in Lean.

## Constants: where the bound becomes non-trivial

[opt.py](opt.py) (exact integers) minimises d = (t−1)k + Σ_{l<r}(l+g) + 1 + (n − rk) over all admissible parameters: k prime, k ≤ tg + 1, rk ≤ n. Results:
- With the best parameters, 3n + 1 − 4·d_min(n) > 0 for every n from 203 to 20000, and it fails at 202 (also checked by exhaustive brute force).
- The resulting lower bound is about 0.75n at n = 10³, 1.5n at 10⁴, 2.0n at 10⁵ and 2.4n at 10⁶.
- **It beats the trivial n − 1 only from n = 2121, and 2n only from about n = 81750.**

[ExplicitDisperser3nTight.lean](ExplicitDisperser3nTight.lean) has no sorry and uses only the standard axioms. sha256 `259e295dcd330558c504c5de5b4b45622e9d81dcd19d8fe32636fe48f8df2faf`.
- **The parameter rule** ([rule.py](rule.py)): t = 3, m = ⌊3⌊√n⌋/2⌋, k = the least prime in (m, 2m], g = ⌊(k+1)/3⌋, r = ⌊n/k⌋.
- **`FamT`** is the concrete construction with these parameters. `FamT_gate_bound` (project model) and `FamT_gate_bound_B2` (B₂) give 3n + 1 ≤ size + 4·dT n, with `dT_lt`: 4·dT n < 3n + 1 for n ≥ 1764. The rule's true threshold is 256, computed to 200000 but not proved; the gap comes from Bertrand's postulate.

**Caveat.** With t fixed, dT n is about 0.56n–0.65n. So FamT's bound is positive from n = 1764 (proved) but stays below n − 1, and it is not 3n − o(n). FamC remains the asymptotic family. A Lean bound that beats n − 1 at moderate n would need t growing with n; that is not done.

## Toward beating 3n: Find–Golovnev–Hirsch–Kulikov, conditional on their step lemma

[FGHKConditional.lean](FGHKConditional.lean) (5093 lines: the B₂ base plus about 1450 new) has no sorry and uses only the standard axioms. sha256 `9b815e59d4e5c217000951d638f7a55abf7181411727db84f5486d7419a4f1f6`. It follows ECCC TR15-166, (3 + 1/86)n − o(n).
- **rdq-sources:** `SP91.RDQ` (Definition 1), `RDQ.contains_affine` (Proposition 4), and `rdq_of_disp`: an affine disperser for dimension d is an rdq-disperser for dimension 2d (Corollary 2). `SP92.FamC_rdq`.
- **Lemma 3:** `SP101.lemma3`. For a well-formed circuit with no xor part computing an affine disperser of dimension d, 2·(troubled gates) < n + 5d.
- **The open hypothesis:** `SP101.Step n d f`, which is FGHK Theorem 2 for circuits of least measure mu43 = 43g + 65q + t + 260i. It is stated as a hypothesis and **not proved**: it is the paper's long case analysis.
- **From it:** `theorem1`, `corollary3_ordinary`, and `fghk_B2_conditional`. For any well-formed B₂ circuit B computing an affine disperser of dimension d, Step at 2d implies 259n < 86·size + 1565d + 1560, i.e. size > 3.0116n − 18.2d − 18.1. `SP92.FamC_fghk_B2` instantiates this for the explicit family.

**Caveats:**
- The bound is conditional on `Step`.
- The circuit model's details have not been checked against the paper's case analysis: out-degree ignores the output designation, troubled gates need two distinct inputs, every xor-part gate counts, and circuits read free variables only. So `Step` as stated here could be false even though the paper's Theorem 2 is true. In that case this theorem would be vacuous.
- This result needs well-formed circuits; the unconditional 3n + 1 bound above does not.
- The gain over 3n + 1 − 4d needs d < n/1226, so for this family it appears only at astronomically large n.

## Context: stronger bounds now exist

Mishra and Santhanam, [ECCC TR26-260](https://eccc.weizmann.ac.il/report/2026/260/) (revision of 3 November 2026), prove 4n − O(log n) over B₂ for an explicit function in P, by gate elimination over a space of independent parameters. A Lean formalization of 4n − 9d for affine dispersers exists in [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) (PR #7449, merged 22 November 2026). We have not reviewed it.

So the 3n + 1 bound here and the FGHK-conditional file are superseded as bounds. What remains specific to this folder:
- the statement on the pequalnp.com project's own circuit model, importing only Mathlib and the project Defs;
- our own proof of the Ben-Sasson–Kopparty disperser.

## Power basis and a computable evaluator

[ExplicitDisperser3nEval.lean](ExplicitDisperser3nEval.lean) is the self-contained file above plus about 300 lines. It imports only Mathlib and `PEqualNP.Defs.CircuitLowerBounds`. It has no sorry, `native_decide` or `axiom`, and its axioms are propext, Classical.choice and Quot.sound. sha256 `a7fd76e53e7cea45c2be420e84254cdaf15713bab8ed1722a0b15aa2e6b020ef`.
- `FamP_disperser`, `FamP_gate_bound`: the same bounds hold for every irreducible p over F₂ with deg p = k(n). The field is F₂[X]/(p), the coordinates are the power basis and the functional is the constant coefficient.
- `evalBits` is an ordinary computable definition. Its inputs are the coefficients of p and the n input bits, and it uses only polynomial arithmetic on coefficient vectors. `evalBits_eq` proves that it equals the family, and `evalBits_disperser` and `evalBits_gate_bound` restate the two theorems for it. The file evaluates one GF(4) example with `#eval`.

**Finding p.** Shoup's deterministic algorithm (Math. Comp. 54 (1990) 435–447, doi:10.2307/2008704) finds an irreducible polynomial of any given degree over F₂ in time polynomial in that degree. We checked this against the abstract and secondary sources only. The step is not formalised, so the Lean result is explicit given p, which is k(n) = O(n^(3/5)) bits. No running-time bound for `evalBits` is formalised either.

**Even degree fails for some block parameters.** For even k, let L be the subfield of index 2, and t the exponent in the construction. Whenever the class of M in K*/L* is a t-th power, which always holds if gcd(t, 2^(k/2)+1) = 1, suitable block scalars make f identically 0 on a subspace of dimension (blocks kept)·k/2. That is far above n^(4/5). [subfield.py](subfield.py) finds such scalars for k = 4, 6, 8, 10, including the trinomial x⁶ + x³ + 1. In all six runs f is 0 on every point of the subspace (up to 32,768 points each); the subspace has dimension n/2 in five runs and 8 of n = 20 in the sixth. Since 3 divides 2^(3^l) + 1, the trinomial degrees 2·3^l fail at least for t ≡ 0 mod 3. A subfield of index 3 gives the same in a reviewer's run (k = 9). This is not a proof that prime degree is necessary for every (k, t).
