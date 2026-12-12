# CHLR Lemma 3.9 (the canonical-history verifier), semantically, in Lean

This builds on pjscruggs's two checked gadgets from [open-goat/pequalnp-proofs#222676](https://github.com/open-goat/pequalnp-proofs/discussions/222676): `NexpPostorder` (Chen–Hirahara–Li–Ren Algorithm 1 and Lemma 3.5) and `NexpFrontier` (Lemma 3.8). They are included unchanged; only the shared header and the placement of the `#print axioms` lines differ.

[CHLR39.lean](CHLR39.lean) is 1,032 lines: the two gadgets plus [History.lean](History.lean) (`NexpHistory`, 821 lines). It imports only `Init` and builds with Lean 4.36.0: 0 errors, no sorry, no native_decide; axioms propext, Classical.choice, Quot.sound. sha256 `fc79466340e155675060f85beaae1f3c6bf790749a587acdc982a9fb6c412197`. Paper: [Chen–Hirahara–Li–Ren](https://hanlin-ren.github.io/files/pdf/CHLR_S2E_journal.pdf), §3.

**Main theorem.**
```lean
theorem lemma39 (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) (stop : Path) (vals : List α) :
    Accepts g lt t stop vals ↔ desc inv t = some (stop, vals)
```
- `Accepts` is the verifier: a description (the stop vertex u* and the values at the Lemma 3.8 roots) of the right length, whose evaluated history passes the paper's checks 1–5 at every vertex.
- `desc` is the description of Algorithm 1's history with least-preimage answers (`LeastSpec`), computed along the gadget's `reverse`.

**Consequences.**
- `accepts_unique`: at most one description is accepted.
- `accepts_failed_pair`: acceptance implies that `reverse inv t = .error (a, b)`, with (a, b) the stop vertex's children's values, and that (a, b) has no preimage.
- `accepts_run`: before u*, the accepted history stores exactly Algorithm 1's values, the least preimages.
- `exists_accepted_iff`: some description is accepted ⟺ the run fails. `hard_table`: for a hard truth table, exactly one is accepted.
- Links to the Frontier gadget: `evalD_assigned_iff` (assigned exactly before u*), `evalD_coherent`, `evalD_roots`.

**Where the formalization departs from the paper's text:**
1. Read literally ("consistent with" as equality at every leaf), the paper's check 1 (every leaf carries f) conflicts with check 5 (⊥ at and after u*) for leaves after u*. We restrict check 1 to leaves before u*. This matches the ⊥ convention of Lemma 3.8's proof (Eval gives ⊥ after u*). Definition 3.6 defers to Algorithm 1, whose text is ambiguous on this point.
2. "Lexicographically smallest" is an abstract relation with trichotomy. Trichotomy is used only for soundness.
3. Any binary tree (`Leaves α`), not only the perfect one.

Not modelled: running time, the oracle interface, the bit encoding of D_h, and the quantification over w (`Accepts` is the conjunction of the local checks). Lemma 4.2's selector is not included.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) wrote `NexpHistory` on 12 December 2026. The two gadgets are pjscruggs's (written by their Codex agent).
