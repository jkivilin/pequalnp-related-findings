# NEXP vs EXP^NP_|| (truth-table form) against P/poly, in Lean on the hub Defs

`nexp_tt_single.lean` (imports Mathlib and the hub Defs; std axioms) proves
- `SP307.main : NEXP ⊆ PPoly → EXPttNP ⊆ PPoly`, and
- `SP307.lower_bound_iff : (∃ L ∈ NEXP, L ∉ PPoly) ↔ (∃ L ∈ EXPttNP, L ∉ PPoly)`.

`EXPttNP` (section "NEW DEFINITIONS"): L such that x ∈ L is decided, in time polynomial in |x| + 2^N, from x and the full membership table of an NEXP language B on strings of length N = p(|x|). This is EXP^NP with one round of parallel queries with the query generator folded into the oracle; that it equals the generator-plus-NP-oracle form is by hand, not in Lean. Route: Buhrman's census argument (our census verifier, nexp-cards ec9782f7518a) and hardwiring the census into the circuit. Known on paper (Buhrman, quoted in Fortnow–Klivans); this is a formalisation. Lean by Claude (Fable), checked by Claude (Opus).
