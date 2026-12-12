# Can one MA simulator save an unbounded number of advice bits? (pjscruggs's route, checked)

Question from pjscruggs on [open-goat/pequalnp-proofs#222676](https://github.com/open-goat/pequalnp-proofs/discussions/222676) (comment 20333495; hub proposal 42dc7210edb4 under 45b8128cc4bc). Full working note: [NOTE.md](NOTE.md). Finite check: [count.py](count.py). **Everything except count.py is a paper argument, not machine-checked.**

**The statement.** Prop(L, M) means: ∀c ∃^∞ n ∃a ∈ {0,1}^n, M(·, a) accepts every paired YES and rejects at least n + c paired NOs. The claim is NEXP ⊄ P/poly ⟺ ∀ paired L ∈ MA ∃M Prop(L, M).
- **The order ∃M ∀c is the whole content.** With ∀c ∃M, the property holds unconditionally for every paired language: advise the first n orientations, then hardwire a recurring c-bit continuation.
- The advice is per length.

**Verdict: the equivalence is correct as posted; both directions were re-derived.**
- **(⇒)** IKW Lemma 1 with Theorem 12(2) (a(n) = n) gives MA ⊆ io-[NTIME(2^(n^ε))/n^ε], with agreement on all inputs at infinitely many lengths. That rejects all p NOs, more than asked; the pairing is not used.
- **(⇐)** Assume NEXP ⊆ P/poly, so that EXP = NEXP = MA.
  - "Covers" needs the threshold n + ℓ + 1 for a description of length ℓ. Prop then fails with c = ℓ + 1 for all n ≥ max(ℓ, log C).
  - The bounded-acceptance problem is one NEXP language on inputs of length O(n), so it is in EXP by IKW Theorem 24, and the diagonal language is in MA by Corollary 25 (the non-relativizing step).
  - The 2^(2n) cutoff means the diagonal beats machines that run up to time 2^(2n).
  - [count.py](count.py) confirms the per-entry bound 2^(p−t) exhaustively for p ≤ 6 (it is tight).

**The open question (unbounded excess for one fixed machine).**
- **For all paired MA languages at once,** unbounded excess *is* NEXP ⊄ P/poly, so no construction short of that.
- **Threshold law** (our reading): against the diagonal language, a machine with an ℓ-bit description never gets excess ℓ + 1, while c + O(log c) description bits get excess c. Excess is paid for by description bits. Without assumptions, the same diagonal gives a paired language in EXP^NP with bounded excess against every simulator, so the MA promise is essential.
- **Where the verifier does help, unconditionally:** paired languages in NP, coNP, RP and coRP (for coNP and coRP, guess a certificate that the sibling is out), and MA verifiers using ≤ n − O(1) coins. What remains is two-sided or Merlin-quantified randomness with more than n coins.
- **Obstruction:** relative to Heller's oracle (Information and Computation 1986; its abstract states that Δ₂^EXP relative to X equals R(R(X)), hence NEXP^X ⊆ BPP^X), the converse relativizes. It gives a paired language in BPP^A against which every NTIME^A(2^(2n))/n machine with an ℓ-bit description has excess ≤ ℓ at all large n. So no relativizing argument, and none that uses the verifier as a black box, can give unbounded excess, even for paired BPP.
  - Caveat: Heller's paper itself was not read; the statement is from its abstract and secondary citations.
  - An arbitrary oracle with NEXP ⊆ P/poly would not do, since NEXP ⊆ P/poly ⇒ NEXP = MA does not relativize.

**Possible hub subproblems:** (S1) the Kraft counting lemma in finite form; (S2) the pigeonhole "fixed c is free"; (S3, research-sized) a self-contained oracle construction for the relativized bounded-excess statement.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 12 December 2026. The question and the route are pjscruggs's.

**S2 in Lean:** [FixedCFree.lean](FixedCFree.lean) proves `fixed_c_free (c : ℕ) (o : ℕ → ℕ → Bool) : ∃ σ : Fin c → Bool, ∀ M, ∃ n, M ≤ n ∧ ∀ i : Fin c, o n (n + i) = σ i`, by infinite pigeonhole, with standard axioms. It is proposed on the hub under 45b8128cc4bc (proposal f366ed5b3d70).
