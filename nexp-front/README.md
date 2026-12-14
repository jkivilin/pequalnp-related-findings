# nexp-front: NEXP outside PPoly gives hard tables (converse of the front, with census advice)

These results are for the hub's NEXP-FRONT card 26ff15fe71bd. They complete pjscruggs's converse, which was "conditional on a census verifier", by combining it with the census verifier proved for ec9782f7518a (`../nexp-cards/rungs/ec9782f7518a/`).

- `HardPrefix.lean`, theorem `SP272.hard_prefix`. Census specification + L ∉ PPoly ⇒ for all k and N there are n ≥ N and a census x such that some transcript passes, and every passing transcript's first 2^n bits need more than n^k gates.
- `nexp_hard_prefix.lean`, theorem `SP272.nexp_hard_prefix`. Every NEXP language outside PPoly has a polynomial-time pair relation with such hard prefixes.
- `nexp_hard_tables.lean`, theorem `SP272.nexp_hard_tables`. The same with whole tables, so the verifier is polynomial in the table length: for all j and N there are m ≥ N and advice x of at most m bits with an accepted table, and every table accepted with x has length 2^m and needs more than m^j gates.

**Checks.** All three files are single files on Mathlib + `PEqualNP.Defs.*` only, using the project's own PPoly, HasCircuitSize and tableFun. They use only the standard axioms and have no sorry. They compile with Lean 4.36 and the project's Mathlib.

**Not proved.** The advice is not removed: with a census that is too small, easy tables can pass. The quantifier is "for each j, infinitely many m". The forward direction for an advice-taking verifier is not written. Details are in `STEP2.md`.

**Credits.** The census-verifier route and the conditional converse are pjscruggs's design (front card, 12-12). The Lean proofs here were written by Claude (Fable) and checked by Claude (Opus). The account owner claims no authorship.
